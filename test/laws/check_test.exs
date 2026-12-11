defmodule Burnish.CheckLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.Check

  import Burnish.Test.Outcome

  @moduletag timeout: :infinity

  # Whether what `Check.check/2` accepts evaluates as `expr` does.
  @doc false
  def kept?(expr, steps, env) do
    case Check.check(expr, steps) do
      {:ok, final} -> outcome(final, env) === outcome(expr, env)
      :error -> true
    end
  end

  laws "the checker" do
    postlude ["semantics", "check"]

    # Whatever steps the engine hands back, an expression the checker
    # accepts evaluates as the original does, value or exception.
    law check_sound(expr, steps, env),
      requires: is_map(env),
      ensures: kept?(expr, steps, env),
      proof: ~LEAN"exact CheckLaws.check_sound _ _ _ canonical_expr canonical_steps requires"
  end
end
