module

public import Elixir.Burnish.Core
public import Elixir.Burnish.CoreLawsTest
public import Elixir.Burnish.Test.Outcome
public import Semantics.Core

@[expose] public section

namespace CoreLaws

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.CoreLawsTest
open Elixir.Burnish.Test.Outcome
open Semantics

theorem integer_sound (e env : Term)
    (requires : «integer_sound:requires/2» e env = .ok Term.true) :
    «integer_sound:ensures/2» e env = .ok Term.true := by
  unfold «integer_sound:requires/2» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «integer_sound:ensures/2» «integer_or_raises?/2»
  cases he : «eval/2» e env with
  | ok v =>
    obtain ⟨n, rfl⟩ := integer_spec e hi env _ he
    simp [outcome_ok he, bind, Except.bind]
  | error ex =>
    have nx : ex ≠ .exhausted := fun h => eval_nx e env (by rw [he, h])
    rw [outcome_error he nx]
    cases ex <;> simp_all [bind, Except.bind, Exception.classTerm]

theorem total_sound (e env : Term)
    (requires : «total_sound:requires/2» e env = .ok Term.true) :
    «total_sound:ensures/2» e env = .ok Term.true := by
  unfold «total_sound:requires/2» at requires
  obtain ⟨hm, ht⟩ := andAlso_true requires
  obtain ⟨v, hv⟩ := total_spec e ht env hm
  unfold «total_sound:ensures/2» «returns?/2»
  simp [outcome_ok hv, bind, Except.bind]

theorem add_zero (e env : Term)
    (requires : «add_zero:requires/2» e env = .ok Term.true) :
    «add_zero:ensures/2» e env = .ok Term.true := by
  unfold «add_zero:requires/2» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «add_zero:ensures/2»
  have same : «outcome/2»
      (.tuple #[.atom "op", .atom "add", e, .tuple #[.atom "lit", .integer 0]]) env =
      «outcome/2» e env := by
    unfold «outcome/2»
    rw [eval_add_zero e env hi]
  rw [same]
  obtain ⟨o, ho⟩ := outcome_ret e env
  simp [ho, bind, Except.bind]

theorem mul_zero (e env : Term)
    (requires : «mul_zero:requires/2» e env = .ok Term.true) :
    «mul_zero:ensures/2» e env = .ok Term.true := by
  unfold «mul_zero:requires/2» at requires
  obtain ⟨h1, ht⟩ := andAlso_true requires
  obtain ⟨hm, hi⟩ := andAlso_true h1
  obtain ⟨v, hv⟩ := total_spec e ht env hm
  obtain ⟨n, rfl⟩ := integer_spec e hi env _ hv
  have he : «eval/2» (.tuple #[.atom "op", .atom "mul", e, .tuple #[.atom "lit", .integer 0]])
      env = .ok (.integer 0) := by
    simp [«eval/2», hv, bind, Except.bind, «apply_op/3»]
  unfold «mul_zero:ensures/2»
  simp [outcome_ok he, bind, Except.bind]

theorem replace_root (e n : Term) : «replace_root:ensures/2» e n = .ok Term.true := by
  simp [«replace_root:ensures/2», «replace/3», bind, Except.bind]

end CoreLaws
