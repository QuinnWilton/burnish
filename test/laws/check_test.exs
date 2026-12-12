defmodule Burnish.CheckLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Burnish.{Check, Lower, Rewrite}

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

  # Whether `printed`, if the validator accepts it in place of `ast`,
  # lowers to a term that evaluates as `ast`'s does.
  @doc false
  def replaces?(ast, steps, printed, env, state) do
    case Rewrite.valid?(ast, steps, printed) do
      true ->
        case {Lower.lower(printed), Lower.lower(ast)} do
          {{:ok, new}, {:ok, old}} -> outcome(new, env, state) === outcome(old, env, state)
          _other -> false
        end

      _refused ->
        true
    end
  end

  # Whether what `rewrite/2` returns is what the validator accepts.
  @doc false
  def validated?(ast, steps) do
    case Rewrite.rewrite(ast, steps) do
      {:ok, printed} -> Rewrite.valid?(ast, steps, printed)
      _refused -> true
    end
  end

  # `lower/1`'s clauses take Lean more than its default budget to
  # translate (its equations), so the groups that reach it get more.
  laws "the checker", options: [maxHeartbeats: 800_000] do
    postlude ["semantics", "analyses", "lowering", "check"]

    # Lean cannot generate the unfolding equation of `lower/1` by
    # structural recursion: its variable clause's guard falls through to
    # the operator clauses its pattern overlaps.
    termination_suffix &Lower.lower/1, ~LEAN"termination_by sizeOf _0"

    # Whatever steps the engine hands back, an expression the checker
    # accepts evaluates as the original does, in every world: the same
    # value or exception, after the same calls.
    law check_sound(expr, steps, env, state),
      requires: is_map(env),
      ensures: kept?(expr, steps, env, state),
      proof: ~LEAN"exact CheckLaws.check_sound _ _ _ _ canonical_expr canonical_steps requires"

    # The whole trusted path, from the AST read to the AST printed: any
    # AST the validator accepts in place of the original, however it was
    # built, lowers to a term that evaluates as the original's does, in
    # every environment and every world.
    law valid_sound(ast, steps, printed, env, state),
      requires: is_map(env),
      ensures: replaces?(ast, steps, printed, env, state),
      proof:
        ~LEAN"exact CheckLaws.valid_sound _ _ _ _ _ canonical_ast canonical_steps canonical_printed requires"

    # And the formatter prints only what the validator accepted.
    law rewrite_valid(ast, steps),
      requires: match?({:ok, _printed}, Rewrite.rewrite(ast, steps)),
      ensures: validated?(ast, steps),
      proof: ~LEAN"exact CheckLaws.rewrite_valid _ _ requires"
  end
end
