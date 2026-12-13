defmodule Burnish.Check do
  @moduledoc """
  Replays a rewrite's certificate: the trusted part of burnish.

  The untrusted e-graph engine hands back its steps, each a rule and the
  path of the subexpression it rewrites, and `check/2` replays them on
  the original. Side conditions are decided here, by `Burnish.Core`'s
  analyses, so an expression `check/2` gives back evaluates as the
  original does, value or exception, in every environment.

  A total expression (`Core.total?/1`) never raises and makes no calls,
  so a rule may drop, repeat or reorder it. Every other operand a rule
  keeps is evaluated exactly once, in its place.
  """

  alias Burnish.Core

  @typedoc "A rewrite rule."
  @type rule() ::
          :add_zero
          | :mul_zero
          | :add_comm
          | :if_same
          | :fold_add
          | :mul_one
          | :sub_zero
          | :sub_same
          | :eq_same
          | :if_not
          | :if_lit
          | :if_negate
          | :and_lit
          | :or_lit
          | :and_same
          | :or_same
          | :not_not
          | :eq_true
          | :eq_false
          | :if_bool
          | :and_true
          | :or_false
          | :if_or
          | :if_and
          | :not_eq
          | :not_ne
          | :not_lt
          | :not_gt
          | :not_le
          | :not_ge
          | :ne_same
          | :ne_true
          | :ne_false
          | :if_true
          | :if_false
          | :if_not_and
          | :if_not_or
          | :nested_and
          | :nested_or
          | :and_assoc
          | :or_assoc
          | :match_var
          | :case_subject
          | :match_self
          | :match_same

  @typedoc """
  One step of a rewrite: a rule and the path of what it rewrites, or a
  rule applied backwards, with the left side it rewrites back to.
  """
  @type step() :: {rule(), [pos_integer()]} | {:back, rule(), [pos_integer()], Core.t()}

  # The steps come from the untrusted engine, so `check/2` refuses what
  # it cannot replay rather than raising.
  @doc "`expr` with `steps` applied in order, or `:error` if one does not apply."
  @spec check(Core.t(), term()) :: {:ok, Core.t()} | :error
  def check(expr, []), do: {:ok, expr}

  def check(expr, [step | steps]) do
    case step(expr, step) do
      {:ok, next} -> check(next, steps)
      :error -> :error
    end
  end

  def check(_expr, _steps), do: :error

  @doc "`expr` with `rule` applied at `path`, or `:error` if it does not apply there."
  @spec step(Core.t(), term()) :: {:ok, Core.t()} | :error
  def step(expr, {rule, path}) do
    case at(expr, path) do
      {:ok, sub} ->
        case rewrite(rule, sub) do
          {:ok, new} -> {:ok, Core.replace(expr, path, new)}
          :error -> :error
        end

      :error ->
        :error
    end
  end

  # The engine's explanations run through its proof forest in either
  # direction, so a rule may be applied backwards: the subexpression at
  # `path` is replaced by `lhs` when `rule` rewrites `lhs` to exactly it.
  def step(expr, {:back, rule, path, lhs}) do
    case at(expr, path) do
      {:ok, sub} ->
        case rewrite(rule, lhs) do
          {:ok, new} ->
            case new === sub do
              true -> {:ok, Core.replace(expr, path, lhs)}
              false -> :error
            end

          :error ->
            :error
        end

      :error ->
        :error
    end
  end

  def step(_expr, _step), do: :error

  @doc "The subexpression of `expr` at `path`, or `:error` if it leads nowhere."
  @spec at(Core.t(), [pos_integer()]) :: {:ok, Core.t()} | :error
  def at(expr, []), do: {:ok, expr}
  def at({:op, _op, a, _b}, [1 | path]), do: at(a, path)
  def at({:op, _op, _a, b}, [2 | path]), do: at(b, path)
  def at({:not, a}, [1 | path]), do: at(a, path)
  def at({:and, a, _b}, [1 | path]), do: at(a, path)
  def at({:and, _a, b}, [2 | path]), do: at(b, path)
  def at({:or, a, _b}, [1 | path]), do: at(a, path)
  def at({:or, _a, b}, [2 | path]), do: at(b, path)
  def at({:if, c, _t, _e}, [1 | path]), do: at(c, path)
  def at({:if, _c, t, _e}, [2 | path]), do: at(t, path)
  def at({:if, _c, _t, e}, [3 | path]), do: at(e, path)
  def at({:case, s, _c}, [1 | path]), do: at(s, path)
  def at({:case, _s, c}, [2 | path]), do: at(c, path)
  def at({:match, _p, t, _e}, [1 | path]), do: at(t, path)
  def at({:match, _p, _t, e}, [2 | path]), do: at(e, path)
  def at({:cons, h, _t}, [1 | path]), do: at(h, path)
  def at({:cons, _h, t}, [2 | path]), do: at(t, path)
  def at({:tuple, l}, [1 | path]), do: at(l, path)
  def at(_expr, _path), do: :error

  # Why each rule's side condition keeps the outcome:
  #
  #   * `x + 0 → x`, `x * 1 → x` and `x - 0 → x` hold only for integers:
  #     `-0.0 + 0` is `0.0`, and `:a + 0` raises where `:a` does not.
  #   * `x * 0 → 0` also needs `x` total, or it drops `x`'s raise.
  #   * `a + b → b + a` needs both total: of two raising operands, the
  #     first evaluated is the one whose exception escapes.
  #   * `if c, do: t, else: t → t` needs `c` total.
  #   * `x - x → 0`, `x == x → true` and `x != x → false` need `x` total,
  #     or they drop a raise or a call.
  #   * `if !c, do: t, else: e → if c, do: e, else: t` always holds: `!`
  #     never raises and negates truthiness.
  #   * An `if`, `&&` or `||` whose first operand is a literal is decided
  #     by its truthiness.
  #   * `a && a → a` and `a || a → a` need `a` total, or a call in `a`
  #     would be made twice.
  #   * `if c, do: false, else: true → !c` always holds.
  #   * `if a, do: a, else: b → a || b` and `if a, do: b, else: a →
  #     a && b` need `a` total: the `if` evaluates `a` twice.
  #   * `!(a == b) → a != b` and `!(a != b) → a == b` always hold. So do
  #     `!(a < b) → a >= b`, `!(a > b) → a <= b`, `!(a <= b) → a > b` and
  #     `!(a >= b) → a < b`: the term order is total, so each comparison
  #     is its complement negated, floats and integers alike.
  #   * `x != true → !x` and `x != false → x` hold only for booleans.
  #   * `if c, do: true, else: e → c || e` and `if c, do: t, else: false
  #     → c && t` hold only for boolean `c`: `||` and `&&` give `c`
  #     itself, where the `if` gives the literal.
  #   * `if c, do: false, else: e → !c && e` and `if c, do: t, else: true
  #     → !c || t` always hold, as `!c` is a boolean.
  #   * `!!x → x`, `x == true → x`, `x == false → !x`, `if x, do: true,
  #     else: false → x`, `x && true → x` and `x || false → x` hold
  #     only for booleans: `!!1` is `true`, and `1 == true` is `false`.
  #   * A clause whose pattern is a variable and whose body is that
  #     variable gives the subject back, whatever comes after it.
  #   * A `case` whose clauses give the subject back is its subject.
  #   * A clause whose body builds its pattern again, from its variables
  #     and literals, gives back the subject it matched, if no variable
  #     appears twice (the second binding would hide the first) and none
  #     is the subject's own name, `0`. The clauses after it stay: the
  #     pattern may not match.
  #   * A clause that gives the subject back whether or not its pattern
  #     matches is the subject, if the pattern does not bind `0`.
  #
  # One function per rule, so each rule's proof is its own theorem: one
  # match over every rule's pattern is more than Lean elaborates in its
  # budget.
  @doc "What `rule` rewrites `expr` to, or `:error` if it does not apply."
  @spec rewrite(rule(), Core.t()) :: {:ok, Core.t()} | :error
  def rewrite(:add_zero, expr), do: add_zero(expr)
  def rewrite(:mul_zero, expr), do: mul_zero(expr)
  def rewrite(:add_comm, expr), do: add_comm(expr)
  def rewrite(:if_same, expr), do: if_same(expr)
  def rewrite(:fold_add, expr), do: fold_add(expr)
  def rewrite(:mul_one, expr), do: mul_one(expr)
  def rewrite(:sub_zero, expr), do: sub_zero(expr)
  def rewrite(:sub_same, expr), do: sub_same(expr)
  def rewrite(:eq_same, expr), do: eq_same(expr)
  def rewrite(:if_not, expr), do: if_not(expr)
  def rewrite(:if_lit, expr), do: if_lit(expr)
  def rewrite(:if_negate, expr), do: if_negate(expr)
  def rewrite(:and_lit, expr), do: and_lit(expr)
  def rewrite(:or_lit, expr), do: or_lit(expr)
  def rewrite(:and_same, expr), do: and_same(expr)
  def rewrite(:or_same, expr), do: or_same(expr)
  def rewrite(:not_not, expr), do: not_not(expr)
  def rewrite(:eq_true, expr), do: eq_true(expr)
  def rewrite(:eq_false, expr), do: eq_false(expr)
  def rewrite(:if_bool, expr), do: if_bool(expr)
  def rewrite(:and_true, expr), do: and_true(expr)
  def rewrite(:or_false, expr), do: or_false(expr)
  def rewrite(:if_or, expr), do: if_or(expr)
  def rewrite(:if_and, expr), do: if_and(expr)
  def rewrite(:not_eq, expr), do: not_eq(expr)
  def rewrite(:not_ne, expr), do: not_ne(expr)
  def rewrite(:not_lt, expr), do: not_lt(expr)
  def rewrite(:not_gt, expr), do: not_gt(expr)
  def rewrite(:not_le, expr), do: not_le(expr)
  def rewrite(:not_ge, expr), do: not_ge(expr)
  def rewrite(:ne_same, expr), do: ne_same(expr)
  def rewrite(:ne_true, expr), do: ne_true(expr)
  def rewrite(:ne_false, expr), do: ne_false(expr)
  def rewrite(:if_true, expr), do: if_true(expr)
  def rewrite(:if_false, expr), do: if_false(expr)
  def rewrite(:if_not_and, expr), do: if_not_and(expr)
  def rewrite(:if_not_or, expr), do: if_not_or(expr)
  def rewrite(:nested_and, expr), do: nested_and(expr)
  def rewrite(:nested_or, expr), do: nested_or(expr)
  def rewrite(:and_assoc, expr), do: and_assoc(expr)
  def rewrite(:or_assoc, expr), do: or_assoc(expr)
  def rewrite(:match_var, expr), do: match_var(expr)
  def rewrite(:case_subject, expr), do: case_subject(expr)
  def rewrite(:match_self, expr), do: match_self(expr)
  def rewrite(:match_same, expr), do: match_same(expr)
  def rewrite(_rule, _expr), do: :error

  defp add_zero({:op, :add, x, {:lit, 0}}) do
    case Core.integer?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp add_zero(_expr), do: :error

  defp mul_zero({:op, :mul, x, {:lit, 0}}) do
    case Core.integer?(x) and Core.total?(x) do
      true -> {:ok, {:lit, 0}}
      false -> :error
    end
  end

  defp mul_zero(_expr), do: :error

  defp add_comm({:op, :add, a, b}) do
    case Core.integer?(a) and Core.integer?(b) and Core.total?(a) and Core.total?(b) do
      true -> {:ok, {:op, :add, b, a}}
      false -> :error
    end
  end

  defp add_comm(_expr), do: :error

  defp if_same({:if, c, t, e}) do
    case t === e and Core.total?(c) do
      true -> {:ok, t}
      false -> :error
    end
  end

  defp if_same(_expr), do: :error

  defp fold_add({:op, :add, {:lit, m}, {:lit, n}}) do
    case is_integer(m) and is_integer(n) do
      true -> {:ok, {:lit, m + n}}
      false -> :error
    end
  end

  defp fold_add(_expr), do: :error

  defp mul_one({:op, :mul, x, {:lit, 1}}) do
    case Core.integer?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp mul_one(_expr), do: :error

  defp sub_zero({:op, :sub, x, {:lit, 0}}) do
    case Core.integer?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp sub_zero(_expr), do: :error

  defp sub_same({:op, :sub, x, y}) do
    case x === y and Core.integer?(x) and Core.total?(x) do
      true -> {:ok, {:lit, 0}}
      false -> :error
    end
  end

  defp sub_same(_expr), do: :error

  defp eq_same({:op, :eq, x, y}) do
    case x === y and Core.total?(x) do
      true -> {:ok, {:lit, true}}
      false -> :error
    end
  end

  defp eq_same(_expr), do: :error

  defp if_not({:if, {:not, c}, t, e}), do: {:ok, {:if, c, e, t}}

  defp if_not(_expr), do: :error

  defp if_lit({:if, {:lit, v}, t, e}), do: {:ok, if(v, do: t, else: e)}

  defp if_lit(_expr), do: :error

  defp if_negate({:if, c, {:lit, false}, {:lit, true}}), do: {:ok, {:not, c}}

  defp if_negate(_expr), do: :error

  defp and_lit({:and, {:lit, v}, b}), do: {:ok, if(v, do: b, else: {:lit, v})}

  defp and_lit(_expr), do: :error

  defp or_lit({:or, {:lit, v}, b}), do: {:ok, if(v, do: {:lit, v}, else: b)}

  defp or_lit(_expr), do: :error

  defp and_same({:and, a, b}) do
    case a === b and Core.total?(a) do
      true -> {:ok, a}
      false -> :error
    end
  end

  defp and_same(_expr), do: :error

  defp or_same({:or, a, b}) do
    case a === b and Core.total?(a) do
      true -> {:ok, a}
      false -> :error
    end
  end

  defp or_same(_expr), do: :error

  defp not_not({:not, {:not, x}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp not_not(_expr), do: :error

  defp eq_true({:op, :eq, x, {:lit, true}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp eq_true(_expr), do: :error

  defp eq_false({:op, :eq, x, {:lit, false}}) do
    case Core.boolean?(x) do
      true -> {:ok, {:not, x}}
      false -> :error
    end
  end

  defp eq_false(_expr), do: :error

  defp if_bool({:if, x, {:lit, true}, {:lit, false}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp if_bool(_expr), do: :error

  defp and_true({:and, x, {:lit, true}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp and_true(_expr), do: :error

  defp or_false({:or, x, {:lit, false}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp or_false(_expr), do: :error

  defp if_or({:if, a, t, b}) do
    case a === t and Core.total?(a) do
      true -> {:ok, {:or, a, b}}
      false -> :error
    end
  end

  defp if_or(_expr), do: :error

  defp if_and({:if, a, b, e}) do
    case a === e and Core.total?(a) do
      true -> {:ok, {:and, a, b}}
      false -> :error
    end
  end

  defp if_and(_expr), do: :error

  defp not_eq({:not, {:op, :eq, a, b}}), do: {:ok, {:op, :ne, a, b}}
  defp not_eq(_expr), do: :error

  defp not_ne({:not, {:op, :ne, a, b}}), do: {:ok, {:op, :eq, a, b}}
  defp not_ne(_expr), do: :error

  defp not_lt({:not, {:op, :lt, a, b}}), do: {:ok, {:op, :ge, a, b}}
  defp not_lt(_expr), do: :error

  defp not_gt({:not, {:op, :gt, a, b}}), do: {:ok, {:op, :le, a, b}}
  defp not_gt(_expr), do: :error

  defp not_le({:not, {:op, :le, a, b}}), do: {:ok, {:op, :gt, a, b}}
  defp not_le(_expr), do: :error

  defp not_ge({:not, {:op, :ge, a, b}}), do: {:ok, {:op, :lt, a, b}}
  defp not_ge(_expr), do: :error

  defp ne_same({:op, :ne, x, y}) do
    case x === y and Core.total?(x) do
      true -> {:ok, {:lit, false}}
      false -> :error
    end
  end

  defp ne_same(_expr), do: :error

  defp ne_true({:op, :ne, x, {:lit, true}}) do
    case Core.boolean?(x) do
      true -> {:ok, {:not, x}}
      false -> :error
    end
  end

  defp ne_true(_expr), do: :error

  defp ne_false({:op, :ne, x, {:lit, false}}) do
    case Core.boolean?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  defp ne_false(_expr), do: :error

  defp if_true({:if, c, {:lit, true}, e}) do
    case Core.boolean?(c) do
      true -> {:ok, {:or, c, e}}
      false -> :error
    end
  end

  defp if_true(_expr), do: :error

  defp if_false({:if, c, t, {:lit, false}}) do
    case Core.boolean?(c) do
      true -> {:ok, {:and, c, t}}
      false -> :error
    end
  end

  defp if_false(_expr), do: :error

  defp if_not_and({:if, c, {:lit, false}, e}), do: {:ok, {:and, {:not, c}, e}}
  defp if_not_and(_expr), do: :error

  defp if_not_or({:if, c, t, {:lit, true}}), do: {:ok, {:or, {:not, c}, t}}
  defp if_not_or(_expr), do: :error

  # `a && b` gives `a` itself when `a` is falsy, so the `else` runs as
  # before, and evaluates `b` only when `a` is truthy.
  defp nested_and({:if, a, {:if, b, x, e1}, e2}) do
    case e1 === e2 do
      true -> {:ok, {:if, {:and, a, b}, x, e2}}
      false -> :error
    end
  end

  defp nested_and(_expr), do: :error

  defp nested_or({:if, a, x1, {:if, b, x2, e}}) do
    case x1 === x2 do
      true -> {:ok, {:if, {:or, a, b}, x1, e}}
      false -> :error
    end
  end

  defp nested_or(_expr), do: :error

  # Leftwards, as they print without parentheses. Either grouping
  # evaluates each operand in order until one decides.
  defp and_assoc({:and, a, {:and, b, c}}), do: {:ok, {:and, {:and, a, b}, c}}
  defp and_assoc(_expr), do: :error

  defp or_assoc({:or, a, {:or, b, c}}), do: {:ok, {:or, {:or, a, b}, c}}
  defp or_assoc(_expr), do: :error

  defp match_var({:match, {:pvar, v}, {:var, w}, _e}) do
    case v === w do
      true -> {:ok, {:subject}}
      false -> :error
    end
  end

  defp match_var(_expr), do: :error

  defp case_subject({:case, s, {:subject}}), do: {:ok, s}
  defp case_subject(_expr), do: :error

  defp match_self({:match, p, t, e}) do
    names = Core.names(p, [])

    case rebuilds?(p, t) and Core.distinct?(names) and not Core.member?(0, names) do
      true -> {:ok, {:match, p, {:subject}, e}}
      false -> :error
    end
  end

  defp match_self(_expr), do: :error

  defp match_same({:match, p, {:subject}, {:subject}}) do
    case Core.member?(0, Core.names(p, [])) do
      false -> {:ok, {:subject}}
      true -> :error
    end
  end

  defp match_same(_expr), do: :error

  @doc """
  Whether `expr` builds what `pattern` matched, from its variables and
  literals. A literal is an atom, an integer or `[]`, which only itself
  matches exactly; another term can be `===` to a literal without being
  it (a map's keys in another order). A tuple's elements are a short
  closed list, so the tuple matched is one `List.to_tuple/1` can build.
  """
  @spec rebuilds?(Core.pattern(), Core.t()) :: boolean()
  def rebuilds?({:pvar, v}, {:var, w}), do: v === w
  def rebuilds?({:plit, l}, {:lit, m}), do: plain?(l) and l === m
  def rebuilds?({:pcons, ph, pt}, {:cons, h, t}), do: rebuilds?(ph, h) and rebuilds?(pt, t)
  def rebuilds?({:ptuple, pl}, {:tuple, l}), do: elements(pl) <= 255 and rebuilds?(pl, l)
  def rebuilds?(_pattern, _expr), do: false

  defp plain?(l), do: is_atom(l) or is_integer(l) or l === []

  # The number of elements of a list pattern that ends in `[]`, or more
  # than a tuple pattern may have.
  defp elements({:pcons, _h, t}), do: 1 + elements(t)
  defp elements({:plit, []}), do: 0
  defp elements(_pattern), do: 256

  defdelegate names(pattern, acc), to: Core
  defdelegate distinct?(names), to: Core
end
