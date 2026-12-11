defmodule Burnish.CoreLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Core

  @moduletag timeout: :infinity

  # What evaluating `expr` gives: its value, or the exception it raises.
  @doc false
  def outcome(expr, env) do
    {:ok, Core.eval(expr, env)}
  catch
    kind, reason -> {kind, reason}
  end

  # Whether `expr` gives an integer, or raises.
  @doc false
  def integer_or_raises?(expr, env) do
    case outcome(expr, env) do
      {:ok, value} -> is_integer(value)
      _raised -> true
    end
  end

  # Whether `expr` gives a value.
  @doc false
  def returns?(expr, env), do: match?({:ok, _}, outcome(expr, env))

  laws "the core semantics" do
    postlude "core"

    # The analyses: what they claim of an expression holds in every
    # environment.
    law integer_sound(expr, env),
      requires: is_map(env) and Core.integer?(expr),
      ensures: integer_or_raises?(expr, env),
      proof: ~LEAN"exact CoreLaws.integer_sound _ _ requires"

    law total_sound(expr, env),
      requires: is_map(env) and Core.total?(expr),
      ensures: returns?(expr, env),
      proof: ~LEAN"exact CoreLaws.total_sound _ _ requires"

    # Rules over expressions, each with the analyses its guard needs:
    # `x + 0 → x` keeps the outcome when `x` gives only integers, and
    # `x * 0 → 0` also needs `x` never to raise, as it drops `x`.
    law add_zero(expr, env),
      requires: is_map(env) and Core.integer?(expr),
      ensures: outcome({:op, :add, expr, {:lit, 0}}, env) === outcome(expr, env),
      proof: ~LEAN"exact CoreLaws.add_zero _ _ requires"

    law mul_zero(expr, env),
      requires: is_map(env) and Core.integer?(expr) and Core.total?(expr),
      ensures: outcome({:op, :mul, expr, {:lit, 0}}, env) === {:ok, 0},
      proof: ~LEAN"exact CoreLaws.mul_zero _ _ requires"

    # Anchors `Core.replace/3` for the congruence theorem in the proofs.
    law replace_root(expr, new),
      ensures: Core.replace(expr, [], new) === new,
      proof: ~LEAN"exact CoreLaws.replace_root _ _"
  end
end
