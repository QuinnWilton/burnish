defmodule Burnish.CheckLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Check

  import Burnish.Test.Outcome

  @moduletag timeout: :infinity

  # Whether what `Check.check/2` accepts evaluates as `expr` does.
  @doc false
  def kept?(expr, steps, env, state) do
    case Check.check(expr, steps) do
      {:ok, final} -> outcome(final, env, state) === outcome(expr, env, state)
      :error -> true
    end
  end

  laws "the checker" do
    postlude ["semantics", "analyses", "check"]

    # Whatever steps the engine hands back, an expression the checker
    # accepts evaluates as the original does, in every world: the same
    # value or exception, after the same calls.
    law check_sound(expr, steps, env, state),
      requires: is_map(env),
      ensures: kept?(expr, steps, env, state),
      proof: ~LEAN"exact CheckLaws.check_sound _ _ _ _ canonical_expr canonical_steps requires"
  end
end
