defmodule Burnish.SubjectLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import Burnish.Test.Outcome

  alias Burnish.Lower

  @moduletag timeout: :infinity

  # `Core.eval/3` binds a `case`'s subject under `0` while it runs the
  # clauses, a binding Elixir does not have: the clause bodies run with
  # it, and the meaning laws (`test/laws/meaning_test.exs`) state
  # Elixir's side with it too. The law below says no lowered code can
  # tell: whatever `0` holds, or whether it is bound at all, what
  # `lower/1` gives evaluates the same. So a body sees only the
  # variables Elixir would give it.

  @doc false
  def unseen?(code, env, x, s) do
    case Lower.lower(code) do
      {:ok, t} -> outcome(t, Map.put(env, 0, x), s) === outcome(t, env, s)
      _error -> true
    end
  end

  laws "the subject", options: [maxHeartbeats: 2_000_000] do
    postlude ["terms", "semantics", "lowering", "subject"]

    # Lean cannot generate the unfolding equation of `lower/1` by
    # structural recursion: its variable clause's guard falls through to
    # the operator clauses its pattern overlaps.
    termination_suffix &Lower.lower/1, ~LEAN"termination_by sizeOf _0"

    law subject_unseen(code, env, x, s),
      requires: is_map(env),
      ensures: unseen?(code, env, x, s),
      proof: ~LEAN"exact SubjectLaws.subject_unseen _ _ _ _ requires"
  end
end
