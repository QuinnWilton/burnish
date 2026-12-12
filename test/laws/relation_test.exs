defmodule Burnish.RelationLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  # Why burnish keeps the strict relation (`docs/research.md`): a
  # formatter rewrites one expression at a time, so the relation it
  # keeps must hold in every context the expression may sit in. "Raises
  # iff the original raises" does not. The two expressions below both
  # raise, so it relates them, but in a context that catches one
  # exception and not the other, one returns and the other raises.

  # `:a + 1`, written so the compiler does not reject it.
  @doc false
  def bad_sum(a), do: a + 1

  # `hd([])`.
  @doc false
  def bad_head(xs), do: hd(xs)

  # Whether running `f` raises, which is all the weaker relation sees.
  # Caught as an error, not rescued: `rescue` normalizes the reason into
  # an exception struct, which reaches `Inspect` and a cycle Lynx cannot
  # translate.
  @doc false
  def raises?(f) do
    f.()
    false
  catch
    :error, _reason -> true
  end

  # A context that catches the one exception: `:badarith`, which
  # `bad_sum/1` raises and `bad_head/1` does not.
  @doc false
  def caught(f) do
    f.()
  catch
    :error, :badarith -> :caught
  end

  laws "the relation a formatter keeps" do
    postlude "relation"

    law weak_relation_not_kept_by_catch(),
      ensures:
        raises?(fn -> bad_sum(:a) end) and raises?(fn -> bad_head([]) end) and
          caught(fn -> bad_sum(:a) end) === :caught and
          raises?(fn -> caught(fn -> bad_head([]) end) end),
      proof: ~LEAN"""
      exact ⟨1, fun d h => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
        simp only [Lynx.apply_eq]
        exact RelationLaws.weak_relation_not_kept_by_catch k⟩
      """
  end
end
