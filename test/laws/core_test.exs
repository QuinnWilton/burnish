defmodule Burnish.CoreLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Core

  import Burnish.Test.Outcome

  @moduletag timeout: :infinity

  # Whether `expr` gives an integer, or raises.
  @doc false
  def integer_or_raises?(expr, env, state) do
    case outcome(expr, env, state) do
      {{:ok, value}, _after} -> is_integer(value)
      _raised -> true
    end
  end

  # Whether `expr` gives a value, and leaves the world as it was.
  @doc false
  def returns?(expr, env, state) do
    case outcome(expr, env, state) do
      {{:ok, _value}, after_it} -> after_it === state
      _raised -> false
    end
  end

  laws "the core semantics" do
    postlude ["semantics", "analyses", "core"]

    # The analyses: what they claim of an expression holds in every
    # environment.
    law integer_sound(expr, env, state),
      requires: is_map(env) and Core.integer?(expr),
      ensures: integer_or_raises?(expr, env, state),
      proof: ~LEAN"exact CoreLaws.integer_sound _ _ _ requires"

    law total_sound(expr, env, state),
      requires: is_map(env) and Core.total?(expr),
      ensures: returns?(expr, env, state),
      proof: ~LEAN"exact CoreLaws.total_sound _ _ _ requires"

    # Rules over expressions, each with the analyses its guard needs:
    # `x + 0 → x` keeps the outcome when `x` gives only integers, and
    # `x * 0 → 0` also needs `x` never to raise, as it drops `x`.
    law add_zero(expr, env, state),
      requires: is_map(env) and Core.integer?(expr),
      ensures: outcome({:op, :add, expr, {:lit, 0}}, env, state) === outcome(expr, env, state),
      proof: ~LEAN"exact CoreLaws.add_zero _ _ _ requires"

    law mul_zero(expr, env, state),
      requires: is_map(env) and Core.integer?(expr) and Core.total?(expr),
      ensures: outcome({:op, :mul, expr, {:lit, 0}}, env, state) === {{:ok, 0}, state},
      proof: ~LEAN"exact CoreLaws.mul_zero _ _ _ requires"

    # Anchors `Core.replace/3` for the congruence theorem in the proofs.
    law replace_root(expr, new),
      ensures: Core.replace(expr, [], new) === new,
      proof: ~LEAN"exact CoreLaws.replace_root _ _"
  end
end
