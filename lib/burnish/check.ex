defmodule Burnish.Check do
  @moduledoc """
  Replays a rewrite's certificate, the part of burnish that is trusted.

  The e-graph engine that finds a simpler expression is not trusted: it
  hands back the steps of its rewrite, each a rule and the path of the
  subexpression the rule rewrites, and `check/2` replays them on the
  original. A rule applies only where its side condition holds, and that
  condition is decided here, by `Burnish.Core`'s analyses, not by the
  engine. So an expression `check/2` gives back evaluates as the original
  does, value or exception, in every environment: whatever the engine
  got wrong is refused, never applied.
  """

  alias Burnish.Core

  @typedoc "A rewrite rule."
  @type rule() :: :add_zero | :mul_zero | :add_comm | :if_same | :fold_add

  @typedoc """
  One step of a rewrite: a rule and the path of what it rewrites, or a
  rule applied backwards, with the left side it rewrites back to.
  """
  @type step() :: {rule(), [pos_integer()]} | {:back, rule(), [pos_integer()], Core.t()}

  # The steps come from the untrusted engine, so whatever they are,
  # `check/2` refuses what it cannot replay rather than raising.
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
  # Going back loses nothing the step needs, as it names `lhs` in full.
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
  def at(_expr, _path), do: :error

  # Each rule's side condition is what makes it keep the outcome:
  #
  #   * `x + 0 → x` holds only for integers: `0.0 + 0` is `0.0`, but
  #     `-0.0 + 0` is `0.0` too, and `:a + 0` raises where `:a` does not.
  #   * `x * 0 → 0` needs `x` total as well, or it drops `x`'s raise.
  #   * `a + b → b + a` needs both total: of two raising operands, the
  #     first evaluated is the one whose exception escapes.
  #   * `if c, do: t, else: t → t` needs `c` total, or it drops `c`'s raise.
  @doc "What `rule` rewrites `expr` to, or `:error` if it does not apply."
  @spec rewrite(rule(), Core.t()) :: {:ok, Core.t()} | :error
  def rewrite(:add_zero, {:op, :add, x, {:lit, 0}}) do
    case Core.integer?(x) do
      true -> {:ok, x}
      false -> :error
    end
  end

  def rewrite(:mul_zero, {:op, :mul, x, {:lit, 0}}) do
    case Core.integer?(x) and Core.total?(x) do
      true -> {:ok, {:lit, 0}}
      false -> :error
    end
  end

  def rewrite(:add_comm, {:op, :add, a, b}) do
    case Core.integer?(a) and Core.integer?(b) and Core.total?(a) and Core.total?(b) do
      true -> {:ok, {:op, :add, b, a}}
      false -> :error
    end
  end

  def rewrite(:if_same, {:if, c, t, e}) do
    case t === e and Core.total?(c) do
      true -> {:ok, t}
      false -> :error
    end
  end

  def rewrite(:fold_add, {:op, :add, {:lit, m}, {:lit, n}}) do
    case is_integer(m) and is_integer(n) do
      true -> {:ok, {:lit, m + n}}
      false -> :error
    end
  end

  def rewrite(_rule, _expr), do: :error
end
