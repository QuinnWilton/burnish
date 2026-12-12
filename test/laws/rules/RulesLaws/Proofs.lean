module

public import Elixir.Burnish.RulesLawsTest
public import Sides

@[expose] public section

/-
A rule `lhs → rhs` is sound for the values its guard admits when its two
sides are equal as `Except` values: the same value, or the same
exception. `Sides.same` is what each rule's `name?/1` computes from its
sides, and `Sides.same_of_eq` turns that equality into the law. The counterexamples
at the end are values on which the unguarded rules change the outcome.
-/

namespace RulesLaws

open Lynx
open Elixir.Burnish.RulesLawsTest
open Sides

theorem int_of (t : Term) (h : Erlang.erlang.«is_integer/1» t = .ok Term.true) :
    ∃ i, t = .integer i := by
  cases t <;> simp_all [Erlang.erlang.«is_integer/1», Term.true, Term.false]

theorem bool_of (t : Term) (h : Erlang.erlang.«is_boolean/1» t = .ok Term.true) :
    t = .atom "true" ∨ t = .atom "false" := by
  unfold Erlang.erlang.«is_boolean/1» at h
  split at h <;> simp_all [Term.true, Term.false]

theorem add_zero_integer (x : Term) (requires : «add_zero_integer:requires/1» x = .ok Term.true) :
    «add_zero_integer:ensures/1» x = .ok Term.true := by
  obtain ⟨n, rfl⟩ := int_of _ requires
  exact same_of_eq (by simp [«add_zero_lhs/1», «add_zero_rhs/1»]) (by simp [«add_zero_lhs/1»])

theorem sub_same_integer (x : Term) (requires : «sub_same_integer:requires/1» x = .ok Term.true) :
    «sub_same_integer:ensures/1» x = .ok Term.true := by
  obtain ⟨n, rfl⟩ := int_of _ requires
  exact same_of_eq (by simp [«sub_same_lhs/1», «sub_same_rhs/1»]) (by simp [«sub_same_lhs/1»])

theorem and_false_boolean (x : Term) (requires : «and_false_boolean:requires/1» x = .ok Term.true) :
    «and_false_boolean:ensures/1» x = .ok Term.true := by
  rcases bool_of _ requires with rfl | rfl
  · have e : «and_false_lhs/1» (.atom "true") = .ok (.atom "false") := rfl
    exact same_of_eq (by rw [e]; rfl) (by rw [e]; simp)
  · have e : «and_false_lhs/1» (.atom "false") = .ok (.atom "false") := rfl
    exact same_of_eq (by rw [e]; rfl) (by rw [e]; simp)

theorem if_not (x : Term) : «if_not:ensures/1» x = .ok Term.true :=
  same_of_eq rfl (by
    simp only [«if_not_lhs/1», Lynx.Except.guard_ok]
    split <;> simp)

theorem or_false (x : Term) : «or_false:ensures/1» x = .ok Term.true :=
  same_of_eq rfl (by simp [«or_false_lhs/1»])

theorem cons (x xs : Term) : «cons:ensures/2» x xs = .ok Term.true :=
  same_of_eq rfl (by simp [«cons_lhs/1»])

/-! Unguarded, the rules change outcomes. -/

/-- `x + 0 → x` on an atom: the left side raises `badarith`. -/
example : «add_zero?/1» (.atom "a") = .ok Term.false := rfl

/-- `x && false → false` on `nil`: the left side is `nil`. -/
example : «and_false?/1» (.atom "nil") = .ok Term.false := rfl

/-
On floats, `x + 0 → x` fails at `-0.0` (the sum is `0.0`, so `is_number(x)`
is no guard) and `x - x → 0` fails at every float (the difference is `0.0`).
Both hold on OTP 29, but neither is stated here: Lynx's float arithmetic is
`@[no_expose]`, so the kernel cannot evaluate it outside Lynx, not even on
constants.
-/

end RulesLaws
