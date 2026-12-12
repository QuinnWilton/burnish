module

public import Elixir.Burnish.CallsLawsTest
public import Sides

@[expose] public section

/-!
Rules about calls the corpus holds. Each is sound because of what the
call returns, whatever its arguments: `is_map_key/2` and
`:lists.keymember/3` return a boolean or raise, so comparing their
result with `true`, or testing its truthiness, changes nothing.
`length(xs) == 0 → xs == []` is not sound even for lists: `length/1`
raises on an improper list, which `xs == []` does not.
-/

namespace CallsLaws

-- One simp call serves several cases, each needing part of its list.
set_option linter.unusedSimpArgs false

open Lynx
open Sides
open Elixir.Burnish.CallsLawsTest

theorem has_key_true (m k : Term) : «has_key_true:ensures/2» m k = .ok Term.true :=
  same_of_eq
    (by
      cases m <;>
        simp [«has_key_true_lhs/1», «has_key_true_rhs/1», Erlang.erlang.«is_map_key/2»,
          Erlang.erlang.«==/2»] <;>
        split <;> simp_all [Term.true, Term.false])
    (by
      cases m <;>
        simp [«has_key_true_lhs/1», Erlang.erlang.«is_map_key/2», Erlang.erlang.«==/2»])

theorem has_key_not_not (m k : Term) : «has_key_not_not:ensures/2» m k = .ok Term.true := by
  refine same_of_eq ?_ ?_
  all_goals
    cases m <;> simp [«has_key_not_not_lhs/1», «has_key_not_not_rhs/1»,
      Erlang.erlang.«is_map_key/2»]
  all_goals
    rename_i es
    cases h : Term.mapLookup es k <;> simp [h, Term.true, Term.false]

/-! `Keyword.has_key?/2`: `:lists.keyfind/3` finds a tuple, finds
nothing, or raises; so `keymember/3` returns a boolean or raises. -/

/-- A boolean, or an exception other than running out. -/
abbrev BoolOrRaises (r : Except Exception Term) : Prop :=
  r = .ok Term.true ∨ r = .ok Term.false ∨ ∃ e, r = .error e ∧ e ≠ .exhausted

theorem keyfind_shape (k : Term) : (l : Term) →
    Erlang.lists.«keyfind/3» k (.integer 1) l = .ok Term.false ∨
      (∃ t, Erlang.lists.«keyfind/3» k (.integer 1) l = .ok (.tuple t)) ∨
      ∃ e, Erlang.lists.«keyfind/3» k (.integer 1) l = .error e ∧ e ≠ .exhausted
  | .cons h t => by
    have ih := keyfind_shape k t
    rw [Erlang.lists.«keyfind/3».eq_def]
    simp only [show ¬((1 : Int) < 1 ∨ 2 ^ 59 ≤ (1 : Int)) by decide, ite_false]
    repeat' split
    all_goals first | exact ih | exact .inr (.inl ⟨_, rfl⟩) | (simp_all; done)
  | .nil => by simp [Erlang.lists.«keyfind/3», Term.false]
  | .integer _ | .float _ | .atom _ | .reference _ | .function .. | .pid _ | .tuple _ | .map _
  | .bitstring .. => by simp [Erlang.lists.«keyfind/3»]

theorem keymember_shape (k l : Term) :
    BoolOrRaises (Erlang.lists.«keymember/3» k (.integer 1) l) := by
  unfold Erlang.lists.«keymember/3»
  rcases keyfind_shape k l with h | ⟨t, h⟩ | ⟨e, h, ne⟩ <;> rw [h] <;> simp_all [BoolOrRaises]

theorem has_key_shape (kw k : Term) : BoolOrRaises (Elixir.Keyword.«has_key?/2» kw k) := by
  unfold Elixir.Keyword.«has_key?/2»
  dsimp only
  cases kw <;> cases k <;>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«is_atom/1», BoolOrRaises]
  all_goals exact keymember_shape _ _

theorem eq_true_of_shape {r : Except Exception Term} (h : BoolOrRaises r) :
    (do let b ← r; Erlang.erlang.«==/2» b (.atom "true")) = r ∧ r ≠ .error .exhausted := by
  rcases h with rfl | rfl | ⟨e, rfl, ne⟩ <;> simp_all [Erlang.erlang.«==/2», Term.true, Term.false]

theorem keyword_true (kw k : Term) : «keyword_true:ensures/2» kw k = .ok Term.true := by
  have := eq_true_of_shape (has_key_shape kw k)
  refine same_of_eq (by simpa [«keyword_true_lhs/1», «keyword_true_rhs/1»] using this.1) ?_
  simp only [«keyword_true_lhs/1»]
  rw [this.1]
  exact this.2

/-! `length(xs) == 0 → xs == []` holds for proper lists only. -/

theorem length_proper (xs : Term) (h : «proper_list?/1» xs = .ok Term.true) :
    ∃ n : Int, Erlang.erlang.«length/1» xs = .ok (.integer n) ∧ 0 ≤ n ∧ (n = 0 ↔ xs = .nil) := by
  induction xs using «proper_list?/1».induct with
  | case1 => exact ⟨0, by simp [Erlang.erlang.«length/1»], by omega, by simp⟩
  | case2 hd tl ih =>
    obtain ⟨n, hn, h0, -⟩ := ih (by simpa [«proper_list?/1»] using h)
    refine ⟨n + 1, by simp [Erlang.erlang.«length/1», hn], by omega, by simp; omega⟩
  | case3 x n1 n2 =>
    unfold «proper_list?/1» at h
    split at h
    · exact (n1 rfl).elim
    · exact (n2 _ _ rfl).elim
    · simp [Term.true] at h

theorem length_zero_proper (xs : Term) (h : «length_zero_proper:requires/1» xs = .ok Term.true) :
    «length_zero_proper:ensures/1» xs = .ok Term.true := by
  obtain ⟨n, hn, -, hz⟩ := length_proper xs h
  refine same_of_eq ?_ (by simp [«length_zero_lhs/1», hn])
  simp only [«length_zero_lhs/1», «length_zero_rhs/1», hn, Lynx.Except.ok_bind]
  by_cases h0 : n = 0
  · subst h0
    simp [hz.mp rfl]
  · cases xs <;> simp_all [Erlang.erlang.«==/2»]

/-- `[1 | 2]`: `length/1` raises `badarg`, while `[1 | 2] == []` is false. -/
theorem length_zero_wrong :
    «length_zero?/1» (.cons (.integer 1) (.integer 2)) = .ok Term.false := by
  simp [«length_zero?/1», «length_zero_lhs/1», «length_zero_rhs/1»,
    Erlang.erlang.«length/1», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»,
    Exception.classTerm, Exception.reason]
  decide

end CallsLaws
