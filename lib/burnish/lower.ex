defmodule Burnish.Lower do
  @moduledoc """
  Moves between Elixir's AST and `Burnish.Core`.

  The core models integer, boolean, `nil` and atom literals, variables,
  `+`, `-`, `*`, `==`, `!=`, `<`, `>`, `<=`, `>=`, `!`, `&&`, `||`,
  `if`/`else` and `unless`/`else`
  (as `if` over `!`), `and`, `or` and `not` on a boolean (as `&&`, `||`
  and `!`), a `cond` of one condition, a `case` on a
  boolean with a `true` and a `false` clause, and a `case` with a clause
  for an atom and then a wildcard (as `if`, on `==` with the atom for
  the second, and printed as the `case` it was). Any other code, a call above all, is lowered as a
  `{:call, code}`: evaluated in place, once, for whatever it returns,
  raises or does. A call that passes a standard function's default
  explicitly is lowered as the call without it (`Burnish.Defaults`),
  and `Enum.map/2` piped into `Map.new/1` or `Enum.into(_, %{})` as
  the one call of `Map.new/2` (`Burnish.Fusion`): each runs the same
  code, and is printed so. Code that holds a match is not lowered at all, as a
  variable it binds may be read after it, and the core reads every
  variable from one environment, unless it is a whole scope of its own:
  an `if`'s or `unless`'s clause, the body of a `cond`'s or a `case`'s
  clause, or the right operand of `&&`, `||`, `and` or `or`, whose
  bindings Elixir keeps to it. There it is a call like any other code,
  and a rewrite that would move it out of its scope prints code that
  does not lower, which `Burnish.Rewrite` refuses.

  This assumes `Kernel`'s operators, `if` and `unless`. A module that imports its
  own (`import Kernel, except: [+: 2]`) means something else by them;
  `Burnish.Formatter` leaves such a file alone.
  """

  alias Burnish.Core
  alias Burnish.Defaults
  alias Burnish.Fusion

  # Written as plain clauses and matches, without `Access`, `Keyword` or
  # `Enum`, so that Lynx translates it: `test/laws/lower_test.exs` proves
  # that what `raise_like/2` builds lowers back to the term it was given.

  @doc "The core expression `ast` stands for, or `:error` if it holds a form the core lacks."
  @spec lower(Macro.t()) :: {:ok, Core.t()} | :error
  # Each clause recurses directly on its own subterms, so Lean sees the
  # recursion is structural; an `if`'s branches are matched in place,
  # `do` before `else` as Elixir requires, and any other keys are refused.
  # A literal the formatter wrapped, or a parenthesized expression.
  def lower({:__block__, _meta, [value]}), do: lower(value)

  def lower({name, _meta, context}) when is_atom(name) and is_atom(context),
    do: variable(name, context)

  def lower({:+, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :add, a, b}})

  def lower({:-, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :sub, a, b}})

  def lower({:*, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :mul, a, b}})

  def lower({:==, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :eq, a, b}})

  def lower({:!=, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :ne, a, b}})

  def lower({:<, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :lt, a, b}})

  def lower({:>, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :gt, a, b}})

  def lower({:<=, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :le, a, b}})

  def lower({:>=, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- lower(b), do: {:ok, {:op, :ge, a, b}})

  def lower({:!, _meta, [a]}), do: with({:ok, a} <- lower(a), do: {:ok, {:not, a}})

  def lower({:&&, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- scope(lower(b), b), do: {:ok, {:and, a, b}})

  def lower({:||, _meta, [a, b]}),
    do: with({:ok, a} <- lower(a), {:ok, b} <- scope(lower(b), b), do: {:ok, {:or, a, b}})

  # `and`, `or` and `not` raise on a left operand that is not a boolean;
  # on one whose every value is a boolean they are `&&`, `||` and `!`.
  # On any other, or with a part that does not lower, they stay a call,
  # as they were before the core modelled them.
  def lower({:and, _meta, [a, b]} = code) do
    case {lower(a), scope(lower(b), b)} do
      {{:ok, a}, {:ok, b}} ->
        case Core.boolean?(a) do
          true -> {:ok, {:and, a, b}}
          _false -> opaque(code)
        end

      _parts ->
        opaque(code)
    end
  end

  def lower({:or, _meta, [a, b]} = code) do
    case {lower(a), scope(lower(b), b)} do
      {{:ok, a}, {:ok, b}} ->
        case Core.boolean?(a) do
          true -> {:ok, {:or, a, b}}
          _false -> opaque(code)
        end

      _parts ->
        opaque(code)
    end
  end

  def lower({:not, _meta, [a]} = code) do
    case lower(a) do
      {:ok, a} ->
        case Core.boolean?(a) do
          true -> {:ok, {:not, a}}
          _false -> opaque(code)
        end

      _error ->
        opaque(code)
    end
  end

  # No `with ... else` here: Elixir compiles its `else` to a local fun,
  # which Lynx translates as a function value, at a level the proofs
  # cannot reach by unfolding.
  def lower({:if, _meta, [c, [{k, t}]]}) do
    case key(k) do
      :do ->
        with(
          {:ok, c} <- lower(c),
          {:ok, t} <- scope(lower(t), t),
          do: {:ok, {:if, c, t, {:lit, nil}}}
        )

      _ ->
        :error
    end
  end

  def lower({:if, _meta, [c, [{k1, v1}, {k2, v2}]]}) do
    with {:ok, c} <- lower(c),
         {:ok, v1} <- scope(lower(v1), v1),
         {:ok, v2} <- scope(lower(v2), v2) do
      case {key(k1), key(k2)} do
        {:do, :else} -> {:ok, {:if, c, v1, v2}}
        _ -> :error
      end
    end
  end

  # `unless` is `if` over a negation: Kernel defines it as `if` with its
  # branches swapped, and `!` swaps them back.
  def lower({:unless, _meta, [c, [{k, t}]]}) do
    case key(k) do
      :do ->
        with {:ok, c} <- lower(c),
             {:ok, t} <- scope(lower(t), t),
             do: {:ok, {:if, {:not, c}, t, {:lit, nil}}}

      _ ->
        :error
    end
  end

  def lower({:unless, _meta, [c, [{k1, v1}, {k2, v2}]]}) do
    with {:ok, c} <- lower(c),
         {:ok, v1} <- scope(lower(v1), v1),
         {:ok, v2} <- scope(lower(v2), v2) do
      case {key(k1), key(k2)} do
        {:do, :else} -> {:ok, {:if, {:not, c}, v1, v2}}
        _ -> :error
      end
    end
  end

  # A `cond` whose last clause is `true` is a chain of `if`s, one per
  # condition: `true` is truthy, so the last clause runs whenever none
  # before it does. Any other `cond` stays a call.
  def lower({:cond, _meta, [[{k, clauses}]]} = code) do
    case {key(k), lower(clauses)} do
      {:do, {:ok, term}} -> {:ok, term}
      _other -> opaque(code)
    end
  end

  # A `case` with a clause for `true` and one for `false`, on a subject
  # whose every value is a boolean, is an `if`: no other value reaches
  # it, so it never raises `CaseClauseError`. On any other subject the
  # two differ, and so for a `true` or `false` clause and then one for
  # any value (`_` or `_name`). On any subject, a clause for an atom,
  # a string or `[]` and then one for any value is an `if` on `==`, which
  # is `===` where one side is an atom, a binary or `[]`. Any other `case` stays a
  # call: an integer pattern matches only integers and `==` takes `1.0`
  # for `1`, and a clause that binds would need its variable
  # substituted.
  def lower({:case, _meta, [s, [{k, [{:->, _m1, [[p1], b1]}, {:->, _m2, [[p2], b2]}]}]]} = code) do
    with {:ok, s} <- lower(s),
         {:ok, b1} <- scope(lower(b1), b1),
         {:ok, b2} <- scope(lower(b2), b2) do
      case {key(k), key(p1), key(p2), Core.boolean?(s)} do
        {:do, true, false, true} ->
          {:ok, {:if, s, b1, b2}}

        {:do, false, true, true} ->
          {:ok, {:if, s, b2, b1}}

        {:do, true, _p2, true} ->
          case wildcard?(p2) do
            true -> {:ok, {:if, s, b1, b2}}
            _false -> opaque(code)
          end

        {:do, false, _p2, true} ->
          case wildcard?(p2) do
            true -> {:ok, {:if, s, b2, b1}}
            _false -> opaque(code)
          end

        {:do, a, _p2, _bool} when is_atom(a) or is_binary(a) or a === [] ->
          case wildcard?(p2) do
            true -> {:ok, {:if, {:op, :eq, s, {:lit, a}}, b1, b2}}
            _false -> opaque(code)
          end

        _ ->
          opaque(code)
      end
    end
  end

  # A `cond`'s clauses, which no expression is (`[c -> t]` does not
  # parse): the `if` for the first, whose `else` is the rest. Lowered by
  # `lower/1` itself, on the list's tail as matched (not rebuilt, nor
  # bound by `=`), so that Lean can derive the function's induction
  # principle (`docs/lynx-limitations.md`).
  def lower([{:->, _m1, [[c], t]}, {:->, _m2, [[last], e]}]) do
    case key(last) do
      true ->
        with {:ok, c} <- lower(c),
             {:ok, t} <- scope(lower(t), t),
             {:ok, e} <- scope(lower(e), e),
             do: {:ok, {:if, c, t, e}}

      _other ->
        :error
    end
  end

  # One clause alone, which no `cond` that lowers ends with.
  def lower([{:->, _m, _args}]), do: :error

  def lower([{:->, _m, [[c], t]} | rest]) do
    with {:ok, c} <- lower(c),
         {:ok, t} <- scope(lower(t), t),
         {:ok, e} <- lower(rest),
         do: {:ok, {:if, c, t, e}}
  end

  # Any other clauses (a head of two expressions, a last clause other
  # than `true`) are refused, so that the `cond` stays a call.
  def lower([{:->, _m, _args} | _rest]), do: :error

  def lower(value), do: literal(value)

  defp literal(value)
       when is_integer(value) or is_atom(value) or is_binary(value) or value === [],
       do: {:ok, {:lit, value}}

  defp literal(value), do: opaque(value)

  # What code that runs in a scope of its own lowers to, from what it
  # lowers to anywhere (`lowered`): code that binds a variable there, in
  # an `if`'s clause or the right operand of `&&` or `and`, binds it for
  # that scope alone, so it is a call like any code the core does not
  # model. Given `lower/1`'s result rather than calling it, so that
  # `lower/1` recurses only on itself.
  defp scope({:ok, term}, _code), do: {:ok, term}
  defp scope(_error, code), do: {:ok, {:call, called(code)}}

  defp opaque(code) do
    case binds?(code) do
      true -> :error
      false -> {:ok, {:call, called(code)}}
    end
  end

  # A call as the code that runs the same: a pipeline one standard
  # function's definition writes as one call, as that call
  # (`Burnish.Fusion`), and a default passed explicitly left out
  # (`Burnish.Defaults`).
  defp called(code), do: Defaults.drop(Fusion.fuse(code))

  # Whether `ast` holds a match whose bindings could reach the code after
  # it: one outside the scopes Elixir keeps a binding to (an `if`'s or
  # `unless`'s clauses, a clause's body, the right operand of `&&`, `||`,
  # `and` and `or`), the scopes `scope/2` lowers as calls. Clause heads bind too,
  # but only within their clause; a head that matches is still refused,
  # as `cond`'s head is a condition.
  defp binds?({:=, _meta, _args}), do: true
  defp binds?({:if, _meta, [c, _clauses]}), do: binds?(c)
  defp binds?({:unless, _meta, [c, _clauses]}), do: binds?(c)
  defp binds?({:->, _meta, [head, _body]}), do: binds?(head)
  defp binds?({:&&, _meta, [a, _b]}), do: binds?(a)
  defp binds?({:||, _meta, [a, _b]}), do: binds?(a)
  defp binds?({:and, _meta, [a, _b]}), do: binds?(a)
  defp binds?({:or, _meta, [a, _b]}), do: binds?(a)
  defp binds?({form, _meta, args}), do: binds?(form) or binds?(args)
  defp binds?({a, b}), do: binds?(a) or binds?(b)
  defp binds?([head | tail]), do: binds?(head) or binds?(tail)
  defp binds?(_leaf), do: false

  # A variable's context is part of its identity: an `x` a macro built
  # (its context the macro's module) is another variable than the `x`
  # written in source. The core names a variable by its name alone, so it
  # takes only the written ones, which are all that parsed source holds.
  defp variable(name, nil) do
    if readable?(name), do: {:ok, {:var, name}}, else: :error
  end

  defp variable(_name, _context), do: :error

  @doc "Whether code may read the variable `name`: `_` cannot be read, and reading `_name` warns."
  @spec readable?(atom()) :: boolean()
  def readable?(name) do
    case Atom.to_string(name) do
      "_" <> _ -> false
      _ -> true
    end
  end

  @doc "Whether `pattern` matches any value and binds nothing code may read."
  @spec wildcard?(Macro.t()) :: boolean()
  def wildcard?({name, _meta, context}) when is_atom(name) and is_atom(context) do
    case readable?(name) do
      true -> false
      false -> true
    end
  end

  def wildcard?(_pattern), do: false

  # The formatter wraps keyword keys as literals.
  defp key({:__block__, _meta, [key]}), do: key
  defp key(key), do: key

  @doc """
  Elixir's AST for `expr`, reusing `original` (the AST it was lowered
  from) wherever `expr` keeps its form: a subtree that lowers to the same
  core is kept as written, and a node of the same form keeps its
  metadata, so a one-line `if` stays one line and a literal keeps its
  token. Only what the rewrite changed is built afresh.

  Reuse is checked, not trusted: the result is lowered again, and if it
  does not give back `expr` the AST is built afresh by `raise_ast/2`.
  """
  @spec raise_like(Core.t(), Macro.t()) :: Macro.t()
  def raise_like(expr, original) do
    candidate = respell(expr, original)

    # The very comparison the law states, so its proof need not take
    # `===` apart.
    if lower(candidate) === {:ok, expr}, do: candidate, else: raise_ast(expr, [])
  end

  defp reuse({:op, :add, a, b} = e, {:+, meta, [oa, ob]} = o),
    do: kept(e, o, {:+, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :sub, a, b} = e, {:-, meta, [oa, ob]} = o),
    do: kept(e, o, {:-, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :mul, a, b} = e, {:*, meta, [oa, ob]} = o),
    do: kept(e, o, {:*, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :eq, a, b} = e, {:==, meta, [oa, ob]} = o),
    do: kept(e, o, {:==, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :ne, a, b} = e, {:!=, meta, [oa, ob]} = o),
    do: kept(e, o, {:!=, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :lt, a, b} = e, {:<, meta, [oa, ob]} = o),
    do: kept(e, o, {:<, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :gt, a, b} = e, {:>, meta, [oa, ob]} = o),
    do: kept(e, o, {:>, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :le, a, b} = e, {:<=, meta, [oa, ob]} = o),
    do: kept(e, o, {:<=, meta, [reuse(a, oa), reuse(b, ob)]})

  defp reuse({:op, :ge, a, b} = e, {:>=, meta, [oa, ob]} = o),
    do: kept(e, o, {:>=, meta, [reuse(a, oa), reuse(b, ob)]})

  # `!`, `&&` and `||` keep the operator they were written with, strict
  # or not, where it still prints the term: one clause each, deciding in
  # its body, as another clause would cost Lean more than it allows to
  # state the equations.
  defp reuse({:not, a} = e, {op, meta, [oa]} = o) do
    case keeps?(op, :!, :not, a) do
      true -> kept(e, o, {op, meta, [reuse(a, oa)]})
      _false -> moved(e, o)
    end
  end

  defp reuse({:and, a, b} = e, {op, meta, [oa, ob]} = o) do
    case keeps?(op, :&&, :and, a) do
      true -> kept(e, o, {op, meta, [reuse(a, oa), reuse(b, ob)]})
      _false -> moved(e, o)
    end
  end

  defp reuse({:or, a, b} = e, {op, meta, [oa, ob]} = o) do
    case keeps?(op, :||, :or, a) do
      true -> kept(e, o, {op, meta, [reuse(a, oa), reuse(b, ob)]})
      _false -> moved(e, o)
    end
  end

  defp reuse({:if, c, t, _e} = e, {:if, meta, [oc, [{k, ot}]]} = o),
    do: kept(e, o, {:if, meta, [reuse(c, oc), [{k, reuse(t, ot)}]]})

  # Each two-branch clause builds its branches in place, in the
  # original's key order: a helper would make the recursion mutual, which
  # Lean cannot see is structural. And it decides in its body, not by
  # more clauses: clauses that overlap cost Lean more than it allows to
  # state their equations.
  #
  # An `else` of `nil` is left out, as `raise_ast/2` leaves it out. If
  # the rewrite negated the condition, the body came from the original
  # `else`; otherwise from its `do`.
  defp reuse({:if, c, t, el} = e, {:if, meta, [oc, [{k1, v1}, {k2, v2}]]} = o) do
    built =
      case {c, el} do
        {{:not, inner}, {:lit, nil}} ->
          {:if, meta, [{:!, line(o), [reuse(inner, oc)]}, [{k1, reuse(t, v2)}]]}

        {_c, {:lit, nil}} ->
          {:if, meta, [reuse(c, oc), [{k1, reuse(t, v1)}]]}

        _other ->
          {:if, meta, [reuse(c, oc), [{k1, reuse(t, v1)}, {k2, reuse(el, v2)}]]}
      end

    kept(e, o, built)
  end

  # An original with two branches has its `do` first, as Elixir requires
  # and `lower/1` checks; each clause keeps the original's keys.
  #
  # `unless` is deprecated, so one the rewrite touched is printed as an
  # `if`: over the negation if the rewrite kept it, and otherwise with
  # the original branches swapped.
  defp reuse({:if, {:not, c}, t, _el} = e, {:unless, meta, [oc, [{k, ot}]]} = o),
    do: kept(e, o, {:if, meta, [{:!, line(o), [reuse(c, oc)]}, [{k, reuse(t, ot)}]]})

  defp reuse({:if, {:not, c}, t, el} = e, {:unless, meta, [oc, [{k1, v1}, {k2, v2}]]} = o) do
    kept(
      e,
      o,
      {:if, meta, [{:!, line(o), [reuse(c, oc)]}, [{k1, reuse(t, v1)}, {k2, reuse(el, v2)}]]}
    )
  end

  defp reuse({:if, c, t, _el} = e, {:unless, meta, [oc, [{k, ot}]]} = o),
    do: kept(e, o, {:if, meta, [reuse(c, oc), [{k, reuse(t, ot)}]]})

  defp reuse({:if, c, t, el} = e, {:unless, meta, [oc, [{k1, v1}, {k2, v2}]]} = o) do
    # The do branch was the else branch, and the other way round.
    kept(e, o, {:if, meta, [reuse(c, oc), [{k1, reuse(t, v2)}, {k2, reuse(el, v1)}]]})
  end

  defp reuse(e, o), do: moved(e, o)

  # Whether the original's operator `op` can print the rewritten term:
  # the lazy one always, the strict one only on a left operand known to
  # be a boolean, as on any other it lowers to a call, not the term.
  defp keeps?(op, lazy, strict, a), do: op === lazy || (op === strict and Core.boolean?(a))

  # A term the rewrite built anew, or moved: a part of the original that
  # lowers to it, printed as written, wherever it sat (an `or` moved
  # under a new `&&` stays an `or`); else its form built afresh, around
  # operands looked up the same way.
  defp moved({:op, op, a, b} = e, o),
    do: found(e, o, {symbol(op), line(o), [moved(a, o), moved(b, o)]})

  defp moved({:not, a} = e, o), do: found(e, o, {:!, line(o), [moved(a, o)]})

  defp moved({:and, a, b} = e, o),
    do: found(e, o, {:&&, line(o), [moved(a, o), moved(b, o)]})

  defp moved({:or, a, b} = e, o),
    do: found(e, o, {:||, line(o), [moved(a, o), moved(b, o)]})

  defp moved({:if, c, t, {:lit, nil}} = e, o),
    do: found(e, o, {:if, line(o), [moved(c, o), [do: moved(t, o)]]})

  defp moved({:if, c, t, el} = e, o),
    do: found(e, o, {:if, line(o), [moved(c, o), [do: moved(t, o), else: moved(el, o)]]})

  defp moved(e, o), do: found(e, o, raise_ast(e, line(o)))

  # The first part of `ast`, outermost first, that lowers to `e`, as
  # `kept/3` prints it; `built` if none does.
  defp found(e, {_form, _meta, args} = ast, built) do
    case lower(ast) === {:ok, e} do
      true -> respelled(e, ast)
      false -> found(e, args, built)
    end
  end

  defp found(e, [ast | rest], built) do
    case found(e, ast, nil) do
      nil -> found(e, rest, built)
      ast -> ast
    end
  end

  defp found(e, {a, b}, built) do
    case found(e, a, nil) do
      nil -> found(e, b, built)
      ast -> ast
    end
  end

  defp found(e, ast, built) do
    case lower(ast) === {:ok, e} do
      true -> respelled(e, ast)
      false -> built
    end
  end

  # A `cond` of one condition is printed as the `if` it is, rewritten or
  # not: credo asks for the `if` (`Credo.Check.Refactor.CondStatements`).
  # Apart from `reuse/2`, as one more clause there costs Lean more than
  # it allows to state that function's equations.
  defp respell(
         {:if, c, t, e},
         {:cond, meta, [[{_k, [{:->, _m1, [[oc], ot]}, {:->, _m2, [[_last], oe]}]}]]}
       ) do
    branches =
      case e do
        {:lit, nil} -> [do: reuse(t, ot)]
        _ -> [do: reuse(t, ot), else: reuse(e, oe)]
      end

    {:if, meta, [reuse(c, oc), branches]}
  end

  # A `cond` of more conditions stays a `cond` while the rewrite leaves
  # it two or more: each `if` down the `else` chain is a clause, and the
  # last `else` the body of a final `true`. Each part is printed as the
  # original wrote it wherever a part of the original lowers to it.
  defp respell(
         {:if, _c1, _t1, {:if, _c2, _t2, _e}} = expr,
         {:cond, meta, [[{k, [_first, _second, _third | _rest] = clauses}]]} = original
       ),
       do: {:cond, meta, [[{k, chain(expr, clauses, original)}]]}

  # A `case` on a boolean stays a `case`, written as its author chose,
  # its clauses in their order, each body the branch for its boolean.
  # Were the condition no longer known to be a boolean, the result would
  # not lower back, and `raise_like/2` would print the `if`. A `case` on
  # an atom stays one while the condition still compares the subject
  # with that atom; once a rewrite changed it, the `if` is printed.
  defp respell(
         {:if, c, t, e} = expr,
         {:case, meta, [os, [{k, [{:->, m1, [[p1], b1]}, {:->, m2, [[p2], b2]}]}]]} = original
       ) do
    case {c, key(p1), key(p2)} do
      {{:op, :eq, s, {:lit, a}}, a1, {_name, _m, _context}} when a === a1 ->
        clauses = [{:->, m1, [[p1], reuse(t, b1)]}, {:->, m2, [[p2], reuse(e, b2)]}]
        {:case, meta, [reuse(s, os), [{k, clauses}]]}

      {_c, p1, _p2} when is_boolean(p1) ->
        clauses =
          case key(p1) do
            true -> [{:->, m1, [[p1], reuse(t, b1)]}, {:->, m2, [[p2], reuse(e, b2)]}]
            _false -> [{:->, m1, [[p1], reuse(e, b1)]}, {:->, m2, [[p2], reuse(t, b2)]}]
          end

        {:case, meta, [reuse(c, os), [{k, clauses}]]}

      _other ->
        reuse(expr, original)
    end
  end

  defp respell(expr, original), do: reuse(expr, original)

  # The clauses of the `if` chain, beside the original's in order, each
  # with its meta, so the blank lines between clauses stay, and its
  # condition and body as written wherever they lower as before.
  defp chain({:if, c, t, e}, [{:->, m, [[oc], ot]} | rest], original) do
    clause = [[kept(c, oc, moved(c, original))], kept(t, ot, moved(t, original))]
    [{:->, m, clause} | chain(e, rest, original)]
  end

  defp chain({:if, c, t, e}, _clauses, original),
    do: [
      {:->, line(original), [[moved(c, original)], moved(t, original)]} | chain(e, [], original)
    ]

  defp chain(e, [{:->, m, [[last], oe]}], original),
    do: [{:->, m, [[last], kept(e, oe, moved(e, original))]}]

  defp chain(e, _clauses, original), do: [{:->, line(original), [[true], moved(e, original)]}]

  defp kept(expr, original, built) do
    case lower(original) do
      {:ok, ^expr} -> respelled(expr, original)
      _ -> built
    end
  end

  # A call is lowered without the default it passes explicitly, so an
  # original that lowers to it is printed as it was lowered, wherever it
  # is reused, once that leaves something out.
  defp respelled({:call, code}, original) do
    case code === bare(original) do
      true -> original
      false -> code
    end
  end

  defp respelled(_expr, original), do: original

  defp bare({:__block__, _meta, [inner]}), do: bare(inner)
  defp bare(ast), do: ast

  defp line({_form, meta, _args}), do: line_of(meta)
  defp line(_ast), do: []

  defp line_of([{:line, line} | _rest]), do: [line: line]
  defp line_of([_entry | rest]), do: line_of(rest)
  defp line_of(_meta), do: []

  @doc "Elixir's AST for `expr`, with `meta` on every node it builds."
  @spec raise_ast(Core.t(), keyword()) :: Macro.t()
  # A literal is wrapped as the formatter's own AST wraps one, so it has a
  # line for the comments above it to stay above.
  def raise_ast({:lit, value}, []), do: value

  def raise_ast({:lit, value}, meta) when is_integer(value),
    do: {:__block__, [{:token, Integer.to_string(value)} | meta], [value]}

  def raise_ast({:lit, value}, meta), do: {:__block__, meta, [value]}
  def raise_ast({:var, name}, meta), do: {name, meta, nil}
  def raise_ast({:call, code}, _meta), do: code

  def raise_ast({:op, op, a, b}, meta),
    do: {symbol(op), meta, [raise_ast(a, meta), raise_ast(b, meta)]}

  def raise_ast({:not, a}, meta), do: {:!, meta, [raise_ast(a, meta)]}
  def raise_ast({:and, a, b}, meta), do: {:&&, meta, [raise_ast(a, meta), raise_ast(b, meta)]}
  def raise_ast({:or, a, b}, meta), do: {:||, meta, [raise_ast(a, meta), raise_ast(b, meta)]}

  # An `else` of `nil` is the one `if` gives without one.
  def raise_ast({:if, c, t, {:lit, nil}}, meta),
    do: {:if, meta, [raise_ast(c, meta), [do: raise_ast(t, meta)]]}

  def raise_ast({:if, c, t, e}, meta),
    do: {:if, meta, [raise_ast(c, meta), [do: raise_ast(t, meta), else: raise_ast(e, meta)]]}

  defp symbol(:add), do: :+
  defp symbol(:sub), do: :-
  defp symbol(:mul), do: :*
  defp symbol(:eq), do: :==
  defp symbol(:ne), do: :!=
  defp symbol(:lt), do: :<
  defp symbol(:gt), do: :>
  defp symbol(:le), do: :<=
  defp symbol(:ge), do: :>=
end
