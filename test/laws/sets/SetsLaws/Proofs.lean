module

public import Elixir.Burnish.SetsLawsTest
public import Erlang.program

@[expose] public section

/-!
`Burnish.Fusion` writes `Enum.map(xs, f) |> MapSet.new()` as
`MapSet.new(xs, f)`, for an `f` of one argument. `MapSet.new/2` is
`Enum.map/2` and then `:sets.from_list/2`; `MapSet.new/1` of a list is
`:sets.from_list/2` of it; and `Enum.map/2` returns a list (`map_cell`,
as in the fusion postlude). So the two are one on any subject.
-/

namespace SetsLaws

open Lynx

/-- A list cell or the empty list, what `is_list/1` accepts. -/
def IsCell : Term → Prop
  | .nil => True
  | .cons _ _ => True
  | _ => False

theorem reverse2_cons (l a b : Term) : ∀ r, Erlang.lists.«reverse/2» l (.cons a b) = .ok r → ∃ c e, r = .cons c e := by
  induction l generalizing a b with
  | nil => intro r h; simp [Erlang.lists.«reverse/2»] at h; exact ⟨_, _, h.symm⟩
  | cons x rest _ ih => intro r h; rw [Erlang.lists.«reverse/2»] at h; exact ih _ _ r h
  | _ => intro r h; simp [Erlang.lists.«reverse/2»] at h

theorem reverse1_cell (x r : Term) (h : Erlang.lists.«reverse/1» x = .ok r) : IsCell r := by
  unfold Erlang.lists.«reverse/1» at h
  split at h
  all_goals first
    | (simp at h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [IsCell])
    | (obtain ⟨c, e, rfl⟩ := reverse2_cons _ _ _ r (by simpa [Term.list] using h); trivial)

theorem bind_reverse_cell (x : Except Exception Term) (r : Term)
    (h : (x >>= fun l => Erlang.lists.«reverse/1» l) = .ok r) : IsCell r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok l => exact reverse1_cell l r h

theorem lmap_cell (d : Dispatcher) (xs f : Term) : ∀ r, Elixir.Enum.«-map/2-lists^map/1-/2» d xs f = .ok r → IsCell r := by
  intro r h
  rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h <;> try simp at h
    split at h <;> simp at h
    subst h; trivial
  · simp only [Lynx.Except.guard, Except.tryWith] at h
    split at h
    · repeat' split at h
      all_goals simp only [pure, Except.pure, Erlang.erlang.«error/2», Except.ok.injEq, reduceCtorEq] at h
      all_goals (subst h; trivial)
    · simp_all [Erlang.erlang.«error/2»]

theorem map_cell (d : Dispatcher) (xs f : Term) : ∀ r, Elixir.Enum.«map/2» d xs f = .ok r → IsCell r := by
  intro r h
  unfold Elixir.Enum.«map/2» at h
  simp only [Lynx.Except.guard] at h
  split at h
  · rename_i hk
    have hm : ∃ es, xs = .map es := by
      cases xs <;> simp_all [Term.getMapKeys]
    obtain ⟨es, rfl⟩ := hm
    simp only [Erlang.erlang.«is_list/1», Except.tryWith] at h
    simp only [Term.false] at h
    repeat' split at h
    all_goals (try simp only [bind, Except.bind, pure, Except.pure] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [Except.ok.injEq, reduceCtorEq] at h)
    all_goals first | (subst h; trivial) | exact lmap_cell _ _ _ _ h
  · cases xs
    all_goals simp only [Erlang.erlang.«is_list/1», Except.tryWith] at h
    all_goals first
      | exact lmap_cell _ _ _ _ h
      | (simp only [pure_bind] at h; exact bind_reverse_cell _ _ h)

/-- On any subject, `MapSet.new/2` is `Enum.map/2` and then `MapSet.new/1`. -/
theorem set_fused (d : Dispatcher) (xs f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) :
    Elixir.MapSet.«new/2» d xs f = (Elixir.Enum.«map/2» d xs f >>= Elixir.MapSet.«new/1» d) := by
  unfold Elixir.MapSet.«new/2»
  simp [hf, Term.true]
  cases h : Elixir.Enum.«map/2» d xs f with
  | error e => rfl
  | ok l =>
    have hc := map_cell d xs f l h
    unfold Elixir.MapSet.«new/1»
    cases l <;> simp_all [IsCell, Elixir.Enum.«to_list/1», Erlang.erlang.«is_list/1», Term.getMapKeys]

end SetsLaws
