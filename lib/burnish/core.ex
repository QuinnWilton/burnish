defmodule Burnish.Core do
  @moduledoc """
  The expressions burnish rewrites, and what they mean.

  `eval/3` is the semantics every rule is proved against. It evaluates
  an expression as the BEAM would, with Kernel's own operators, so a rule
  proved equal under `eval/3` keeps the code's value or exception and the
  calls it makes.

  `{:call, code}` stands for code the core does not model, usually a
  call. It may raise, have effects, or return something different each
  time, so evaluation does not look inside it. The world answers each
  call by its code, the values of the variables the code names (of
  every variable, if it calls `binding/0`) and the calls made before it,
  and the call is logged. A world is any such answering, so it may react
  to everything the program has done. Two expressions that evaluate
  alike in every world make the same calls in the same order, so they
  behave alike wherever a call's result depends only on the call, the
  variables it reads and the calls before it.

  `{:case, s, clauses}` evaluates `s` once and binds it as the subject
  of `clauses`, a chain of `{:match, pattern, then, else}`: `then` runs
  with the pattern's variables bound if the subject matches, `else`
  otherwise. The chain ends in `{:fail}`, which raises a `case_clause`
  error as an unmatched `case` does, or in `{:subject}`, which gives the
  subject back as a `with` does. Bindings are kept to the code they
  scope: evaluation passes no environment back out. `{:cons, h, t}` and
  `{:tuple, list}` build a list cell and a tuple of a list's elements.

  A world answers a call that `returns_boolean?/1` names, such as
  `is_atom(x)` or `Map.has_key?(m, k)`, with a boolean or a raise; any
  other value is no answer. `test/laws/calls_test.exs` proves each such
  function does so from its own code. That the code names that function
  is a claim about the source file, which `Burnish.Formatter` keeps.

  `{:op, op, a, b}` is a strict operator: `a` is evaluated, then `b`,
  each once. The comparisons `<`, `>`, `<=` and `>=` never raise
  (Erlang's term order is total), and `a <= b` is `!(a > b)`.
  `{:and, a, b}` and `{:or, a, b}` are `&&` and `||`: `b` is evaluated
  only when `a` does not decide the result.

  Every function has one clause per form, with literal patterns and no
  guard lists, because Lynx translates such clauses to match arms the
  proofs take apart case by case.
  """

  @typedoc "A strict binary operator."
  @type op() :: :add | :sub | :mul | :eq | :ne | :lt | :gt | :le | :ge

  @typedoc "An expression."
  @type t() ::
          {:lit, term()}
          | {:var, atom()}
          | {:op, op(), t(), t()}
          | {:not, t()}
          | {:and, t(), t()}
          | {:or, t(), t()}
          | {:if, t(), t(), t()}
          | {:call, term()}
          | {:case, t(), t()}
          | {:match, pattern(), t(), t()}
          | {:subject}
          | {:fail}
          | {:cons, t(), t()}
          | {:tuple, t()}

  @typedoc """
  A pattern: a variable, which binds what it matches, the wildcard `_`, a
  literal, matched exactly (`===`), a list cell, or a tuple of a list of
  patterns' elements.
  """
  @type pattern() ::
          {:pvar, atom()}
          | {:pwild}
          | {:plit, term()}
          | {:pcons, pattern(), pattern()}
          | {:ptuple, pattern()}

  @typedoc """
  The values of an expression's variables, and under `0` the subject of
  the `case` being matched, which names no source variable.
  """
  @type env() :: %{optional(atom() | 0) => term()}

  @typedoc "What evaluation gives: a value, or the kind and reason of what was raised."
  @type result() :: {:ok, term()} | {:raise, atom(), term()}

  @typedoc """
  The world's answer to each call, keyed by the call's code, the
  environment it runs in and the calls before it (latest first), and the
  calls made so far.
  """
  @type state() :: {%{optional({term(), env(), [term()]}) => result()}, [term()]}

  @doc """
  What `expr` gives under `env` and `state`, and the state after it.
  Evaluation never raises: what the code would raise is its result.
  """
  @spec eval(t(), env(), state()) :: {result(), state()}
  def eval({:lit, value}, _env, state), do: {{:ok, value}, state}
  # A variable is always bound in the code an expression stands for, so
  # reading one never raises.
  def eval({:var, name}, env, state), do: {{:ok, Map.get(env, name)}, state}
  def eval({:call, code}, env, state), do: call(code, env, state)

  def eval({:op, op, a, b}, env, state) do
    case eval(a, env, state) do
      {{:ok, x}, state} ->
        case eval(b, env, state) do
          {{:ok, y}, state} -> {attempt(op, x, y), state}
          raised -> raised
        end

      raised ->
        raised
    end
  end

  def eval({:not, a}, env, state) do
    case eval(a, env, state) do
      {{:ok, x}, state} -> {{:ok, !x}, state}
      raised -> raised
    end
  end

  def eval({:and, a, b}, env, state) do
    case eval(a, env, state) do
      {{:ok, x}, state} -> if(x, do: eval(b, env, state), else: {{:ok, x}, state})
      raised -> raised
    end
  end

  def eval({:or, a, b}, env, state) do
    case eval(a, env, state) do
      {{:ok, x}, state} -> if(x, do: {{:ok, x}, state}, else: eval(b, env, state))
      raised -> raised
    end
  end

  def eval({:if, c, t, e}, env, state) do
    case eval(c, env, state) do
      {{:ok, x}, state} -> if(x, do: eval(t, env, state), else: eval(e, env, state))
      raised -> raised
    end
  end

  def eval({:case, s, clauses}, env, state) do
    case eval(s, env, state) do
      {{:ok, v}, state} -> eval(clauses, Map.put(env, 0, v), state)
      raised -> raised
    end
  end

  def eval({:match, p, t, e}, env, state) do
    case match(p, Map.get(env, 0), env) do
      {:ok, bound} -> eval(t, bound, state)
      :error -> eval(e, env, state)
    end
  end

  def eval({:subject}, env, state), do: {{:ok, Map.get(env, 0)}, state}

  def eval({:fail}, env, state),
    do: {{:raise, :error, {:case_clause, Map.get(env, 0)}}, state}

  def eval({:cons, h, t}, env, state) do
    case eval(h, env, state) do
      {{:ok, x}, state} ->
        case eval(t, env, state) do
          {{:ok, y}, state} -> {{:ok, [x | y]}, state}
          raised -> raised
        end

      raised ->
        raised
    end
  end

  def eval({:tuple, list}, env, state) do
    case eval(list, env, state) do
      {{:ok, xs}, state} -> {tupled(xs), state}
      raised -> raised
    end
  end

  @doc """
  `env` with `pattern`'s variables bound to the parts of `value` they
  match, or `:error` if `value` does not match. The subject is bound
  under `0`, which names no variable of the source.
  """
  @spec match(pattern(), term(), env()) :: {:ok, env()} | :error
  def match({:pvar, name}, value, env), do: {:ok, Map.put(env, name, value)}
  def match({:pwild}, _value, env), do: {:ok, env}

  def match({:plit, lit}, value, env) do
    case value === lit do
      true -> {:ok, env}
      false -> :error
    end
  end

  def match({:pcons, ph, pt}, [h | t], env) do
    case match(ph, h, env) do
      {:ok, env} -> match(pt, t, env)
      :error -> :error
    end
  end

  def match({:ptuple, plist}, value, env) do
    case is_tuple(value) do
      true -> match(plist, Tuple.to_list(value), env)
      false -> :error
    end
  end

  def match(_pattern, _value, _env), do: :error

  @doc "The variables `pattern` binds, in the order it binds them, before `acc`."
  @spec names(pattern(), [term()]) :: [term()]
  def names({:pvar, v}, acc), do: [v | acc]
  def names({:pcons, ph, pt}, acc), do: names(ph, names(pt, acc))
  def names({:ptuple, pl}, acc), do: names(pl, acc)
  def names(_pattern, acc), do: acc

  @doc "Whether no name appears twice in `names`."
  @spec distinct?([term()]) :: boolean()
  def distinct?([name | rest]), do: not member?(name, rest) and distinct?(rest)
  def distinct?(_names), do: true

  @doc "Whether `name` is one of `names`."
  @spec member?(term(), [term()]) :: boolean()
  def member?(name, [other | rest]), do: name === other or member?(name, rest)
  def member?(_name, _names), do: false

  @doc """
  The bindings of `env` that `code` can read: those of the variables it
  names, or all of them if it calls `binding/0`, which reads every one.
  The subject, under `0`, is no variable, so no call sees it.
  """
  @spec visible(Macro.t(), env()) :: env()
  def visible(code, env) do
    env = Map.delete(env, 0)

    case reads_binding?(code) do
      true -> env
      false -> taken(names_in(code, []), env, %{})
    end
  end

  @doc "The variables `code` names, before `acc`."
  @spec names_in(Macro.t(), [atom()]) :: [atom()]
  # Decided in the clause body rather than by a guard, as Lynx translates
  # a guard that falls through to a form Lean's proofs cannot take apart.
  def names_in({form, _meta, args}, acc) do
    case {is_atom(form), is_atom(args)} do
      {true, true} -> [form | acc]
      _other -> names_in(form, names_in(args, acc))
    end
  end

  def names_in({a, b}, acc), do: names_in(a, names_in(b, acc))
  def names_in([h | t], acc), do: names_in(h, names_in(t, acc))
  def names_in(_leaf, acc), do: acc

  defp reads_binding?({form, _meta, args}) do
    case {form, is_list(args)} do
      {:binding, true} -> true
      _other -> reads_binding?(form) or reads_binding?(args)
    end
  end

  defp reads_binding?({a, b}), do: reads_binding?(a) or reads_binding?(b)
  defp reads_binding?([h | t]), do: reads_binding?(h) or reads_binding?(t)
  defp reads_binding?(_leaf), do: false

  defp taken([name | rest], env, acc) do
    case Map.fetch(env, name) do
      {:ok, value} -> taken(rest, env, Map.put(acc, name, value))
      :error -> taken(rest, env, acc)
    end
  end

  defp taken(_names, _env, acc), do: acc

  # A tuple of a proper list's elements; anything else raises as
  # `List.to_tuple/1` does.
  defp tupled(xs) do
    case proper?(xs) do
      true -> {:ok, List.to_tuple(xs)}
      false -> {:raise, :error, :badarg}
    end
  end

  defp proper?([_x | rest]), do: proper?(rest)
  defp proper?([]), do: true
  defp proper?(_other), do: false

  # An unanswered call, or a state that is no world, raises; either way
  # the call is logged.
  defp call(code, env, {answers, log}) do
    case is_map(answers) do
      true ->
        key = {code, visible(code, env), log}

        {typed(code, Map.get(answers, key, {:raise, :error, :no_result})),
         {answers, [code | log]}}

      false ->
        {{:raise, :error, :no_result}, {answers, [code | log]}}
    end
  end

  defp call(code, _env, state), do: {{:raise, :error, :no_result}, {%{}, [code, state]}}

  # A call that returns a boolean answered with another value is no
  # answer, so it raises.
  defp typed(code, {:ok, value}) do
    case returns_boolean?(code) and not is_boolean(value) do
      true -> {:raise, :error, :no_result}
      false -> {:ok, value}
    end
  end

  defp typed(_code, answer), do: answer

  # Kernel's imports cannot be shadowed by a local or another import of
  # the same name and arity without a compile error, and
  # `Burnish.Formatter` leaves alone a file that excludes them
  # (`import Kernel, except: ...`).
  @boolean_functions [
    is_atom: 1,
    is_binary: 1,
    is_bitstring: 1,
    is_boolean: 1,
    is_float: 1,
    is_function: 1,
    is_function: 2,
    is_integer: 1,
    is_list: 1,
    is_map: 1,
    is_map_key: 2,
    is_nil: 1,
    is_number: 1,
    is_pid: 1,
    is_port: 1,
    is_reference: 1,
    is_tuple: 1,
    is_struct: 1,
    is_exception: 1,
    not: 1,
    ===: 2,
    !==: 2
  ]

  @boolean_remotes [
    {:Map, :has_key?, 2},
    {:Map, :equal?, 2},
    {:Keyword, :has_key?, 2},
    {:Keyword, :keyword?, 1},
    {:List, :keymember?, 3},
    {:Integer, :is_even, 1},
    {:Integer, :is_odd, 1}
  ]

  # These return a boolean only for a binary pattern. A compiled pattern
  # goes to `:binary.match/2`, which Lynx's model does not answer, so a
  # call counts only with a literal string pattern.
  @binary_pattern_remotes [
    {:String, :contains?, 2},
    {:String, :ends_with?, 2},
    {:String, :starts_with?, 2}
  ]

  @doc """
  Whether `code` calls a function that returns a boolean or raises,
  whatever its arguments: one of Kernel's, or a standard module's,
  written with the module's name, or a String predicate whose pattern is
  a literal string.
  """
  @spec returns_boolean?(term()) :: boolean()
  def returns_boolean?({{:., _dot, [{:__aliases__, _alias, [module]}, name]}, _meta, args}) do
    case {module, name, arity(args)} in @binary_pattern_remotes do
      true -> literal_pattern?(args)
      false -> {module, name, arity(args)} in @boolean_remotes
    end
  end

  def returns_boolean?({name, _meta, args}), do: {name, arity(args)} in @boolean_functions
  def returns_boolean?(_code), do: false

  @doc """
  The calls `returns_boolean?/1` names: Kernel's by name and arity, and
  the standard modules' by module, name and arity.
  """
  @spec boolean_calls() :: {[{atom(), arity()}], [{atom(), atom(), arity()}]}
  def boolean_calls, do: {@boolean_functions, @boolean_remotes}

  @doc """
  The calls `returns_boolean?/1` names only with a literal string as
  their pattern, by module, name and arity.
  """
  @spec binary_pattern_calls() :: [{atom(), atom(), arity()}]
  def binary_pattern_calls, do: @binary_pattern_remotes

  # A string without interpolation, with or without the formatter's
  # literal wrapper.
  defp literal_pattern?([_subject, pattern]), do: literal_binary?(pattern)
  defp literal_pattern?(_args), do: false

  defp literal_binary?({:__block__, _meta, [value]}), do: is_binary(value)
  defp literal_binary?(value), do: is_binary(value)

  defp arity([_arg | args]), do: arity(args) + 1
  defp arity(_args), do: 0

  defp attempt(op, x, y) do
    {:ok, apply_op(op, x, y)}
  catch
    kind, reason -> {:raise, kind, reason}
  end

  @doc "What the strict operator `op` gives for `x` and `y`, or what it raises."
  @spec apply_op(op(), term(), term()) :: term()
  def apply_op(:add, x, y), do: x + y
  def apply_op(:sub, x, y), do: x - y
  def apply_op(:mul, x, y), do: x * y
  def apply_op(:eq, x, y), do: x == y
  def apply_op(:ne, x, y), do: x != y
  def apply_op(:lt, x, y), do: x < y
  def apply_op(:gt, x, y), do: x > y
  def apply_op(:le, x, y), do: x <= y
  def apply_op(:ge, x, y), do: x >= y

  @doc """
  `expr` with the subexpression at `path` replaced by `new`. A path names
  children by position, from 1; one that leads nowhere raises.
  """
  @spec replace(t(), [pos_integer()], t()) :: t()
  def replace(_expr, [], new), do: new
  def replace({:op, op, a, b}, [1 | path], new), do: {:op, op, replace(a, path, new), b}
  def replace({:op, op, a, b}, [2 | path], new), do: {:op, op, a, replace(b, path, new)}
  def replace({:not, a}, [1 | path], new), do: {:not, replace(a, path, new)}
  def replace({:and, a, b}, [1 | path], new), do: {:and, replace(a, path, new), b}
  def replace({:and, a, b}, [2 | path], new), do: {:and, a, replace(b, path, new)}
  def replace({:or, a, b}, [1 | path], new), do: {:or, replace(a, path, new), b}
  def replace({:or, a, b}, [2 | path], new), do: {:or, a, replace(b, path, new)}
  def replace({:if, c, t, e}, [1 | path], new), do: {:if, replace(c, path, new), t, e}
  def replace({:if, c, t, e}, [2 | path], new), do: {:if, c, replace(t, path, new), e}
  def replace({:if, c, t, e}, [3 | path], new), do: {:if, c, t, replace(e, path, new)}
  def replace({:case, s, c}, [1 | path], new), do: {:case, replace(s, path, new), c}
  def replace({:case, s, c}, [2 | path], new), do: {:case, s, replace(c, path, new)}
  def replace({:match, p, t, e}, [1 | path], new), do: {:match, p, replace(t, path, new), e}
  def replace({:match, p, t, e}, [2 | path], new), do: {:match, p, t, replace(e, path, new)}
  def replace({:cons, h, t}, [1 | path], new), do: {:cons, replace(h, path, new), t}
  def replace({:cons, h, t}, [2 | path], new), do: {:cons, h, replace(t, path, new)}
  def replace({:tuple, l}, [1 | path], new), do: {:tuple, replace(l, path, new)}

  @doc "Whether every value of `expr` is an integer (it may still raise)."
  @spec integer?(t()) :: boolean()
  def integer?({:lit, value}), do: is_integer(value)
  def integer?({:op, :add, a, b}), do: integer?(a) and integer?(b)
  def integer?({:op, :sub, a, b}), do: integer?(a) and integer?(b)
  def integer?({:op, :mul, a, b}), do: integer?(a) and integer?(b)
  def integer?({:if, _c, t, e}), do: integer?(t) and integer?(e)
  def integer?(_expr), do: false

  @doc "Whether every value of `expr` is `true` or `false` (it may still raise)."
  @spec boolean?(t()) :: boolean()
  def boolean?({:lit, value}), do: is_boolean(value)
  def boolean?({:op, :eq, _a, _b}), do: true
  def boolean?({:op, :ne, _a, _b}), do: true
  def boolean?({:not, _a}), do: true
  def boolean?({:and, a, b}), do: boolean?(a) and boolean?(b)
  def boolean?({:or, a, b}), do: boolean?(a) and boolean?(b)
  def boolean?({:if, _c, t, e}), do: boolean?(t) and boolean?(e)
  def boolean?({:call, code}), do: returns_boolean?(code)
  def boolean?({:op, :lt, _a, _b}), do: true
  def boolean?({:op, :gt, _a, _b}), do: true
  def boolean?({:op, :le, _a, _b}), do: true
  def boolean?({:op, :ge, _a, _b}), do: true
  def boolean?(_expr), do: false

  # The clauses name each operator: one over any operator would call
  # `{:op, :foo, a, b}` total, which raises.
  @doc "Whether `expr` never raises and makes no calls."
  @spec total?(t()) :: boolean()
  def total?({:lit, _value}), do: true
  def total?({:var, _name}), do: true
  def total?({:op, :eq, a, b}), do: total?(a) and total?(b)
  def total?({:op, :ne, a, b}), do: total?(a) and total?(b)

  def total?({:op, :add, a, b}),
    do: total?(a) and total?(b) and integer?(a) and integer?(b)

  def total?({:op, :sub, a, b}),
    do: total?(a) and total?(b) and integer?(a) and integer?(b)

  def total?({:op, :mul, a, b}),
    do: total?(a) and total?(b) and integer?(a) and integer?(b)

  def total?({:not, a}), do: total?(a)
  def total?({:and, a, b}), do: total?(a) and total?(b)
  def total?({:or, a, b}), do: total?(a) and total?(b)
  def total?({:if, c, t, e}), do: total?(c) and total?(t) and total?(e)
  def total?({:op, :lt, a, b}), do: total?(a) and total?(b)
  def total?({:op, :gt, a, b}), do: total?(a) and total?(b)
  def total?({:op, :le, a, b}), do: total?(a) and total?(b)
  def total?({:op, :ge, a, b}), do: total?(a) and total?(b)
  def total?(_expr), do: false
end
