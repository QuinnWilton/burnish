defmodule Burnish.Core do
  @moduledoc """
  The expressions burnish rewrites, and what they mean.

  `eval/3` is the semantics every rule is proved against: it evaluates
  an expression as the BEAM would the code it stands for, with Kernel's
  own operators, so a rule proved equal under `eval/3` keeps the
  outcome of the code it rewrites, its value or its exception, and the
  calls it makes.

  `{:call, code}` stands for code the core does not model, a call above
  all. Such code may raise, may have effects, and may return something
  else each time, so evaluation does not look inside it: the world
  answers each call, by its code and the calls made before it, and the
  call is logged. A world is any such answering, so it may react to
  everything the program has done. Two expressions that evaluate alike
  in every world make the same calls in the same order, and so behave
  alike wherever a call's result depends only on what it is and what
  came before it.

  `{:op, op, a, b}` is a strict operator: `a` is evaluated, then `b`,
  each once, as Elixir does. `{:and, a, b}` and `{:or, a, b}` are `&&`
  and `||`: `b` is evaluated only when `a` does not decide the result.

  Every function here has one clause per form, with literal patterns and
  no guard lists: Lynx translates such clauses to plain match arms, which
  the proofs take apart case by case.
  """

  @typedoc "A strict binary operator."
  @type op() :: :add | :sub | :mul | :eq | :ne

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

  @typedoc "The values of an expression's variables."
  @type env() :: %{optional(atom()) => term()}

  @typedoc "What evaluation gives: a value, or the kind and reason of what was raised."
  @type result() :: {:ok, term()} | {:raise, atom(), term()}

  @typedoc """
  The world evaluation runs in: its answer to each call, by the call's
  code and the calls made before it (the latest first), and the calls
  made so far.
  """
  @type state() :: {%{optional({term(), [term()]}) => result()}, [term()]}

  @doc """
  What `expr` gives with its variables given by `env`, its calls answered
  by `state`, and the state after it. Evaluation itself never raises:
  what the code would raise is its result.
  """
  @spec eval(t(), env(), state()) :: {result(), state()}
  def eval({:lit, value}, _env, state), do: {{:ok, value}, state}
  # A variable is always bound in the code an expression stands for, so
  # reading one never raises.
  def eval({:var, name}, env, state), do: {{:ok, Map.get(env, name)}, state}
  def eval({:call, code}, _env, state), do: call(code, state)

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

  # The world answers a call by its code and the calls before it. A call
  # it does not answer, or a state that is no world, makes it raise;
  # either way it is logged.
  defp call(code, {answers, log}) do
    case is_map(answers) do
      true ->
        {Map.get(answers, {code, log}, {:raise, :error, :no_result}), {answers, [code | log]}}

      false ->
        {{:raise, :error, :no_result}, {answers, [code | log]}}
    end
  end

  defp call(code, state), do: {{:raise, :error, :no_result}, {%{}, [code, state]}}

  # What `op` gives for `x` and `y`, or what it raises, caught.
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
  def boolean?(_expr), do: false

  # Integer arithmetic never raises, so an operator on two total
  # integer operands is total. The clauses name each operator: one over
  # any operator would call `{:op, :foo, a, b}` total, which raises.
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
  def total?(_expr), do: false
end
