module

public import Elixir.Burnish.Core
public import Elixir.Burnish.CoreLawsTest
public import Elixir.Burnish.Test.Outcome
public import Semantics.Core
public import Analyses

@[expose] public section

namespace CoreLaws

-- Simp lists name what some cases of a split need and others do not.
set_option linter.unusedSimpArgs false

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.CoreLawsTest
open Elixir.Burnish.Test.Outcome
open Semantics

theorem integer_sound (e env s : Term)
    (requires : «integer_sound:requires/3» e env s = .ok Term.true) :
    «integer_sound:ensures/3» e env s = .ok Term.true := by
  unfold «integer_sound:requires/3» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «integer_sound:ensures/3» «integer_or_raises?/3»
  obtain ⟨o, ho⟩ := outcome_ret e env s
  rw [ho]
  simp only [bind, Except.bind]
  split
  · next v after =>
    obtain ⟨n, rfl⟩ := integer_spec e hi env s _ _ (eval_of_outcome ho)
    simp
  · simp

theorem total_sound (e env s : Term)
    (requires : «total_sound:requires/3» e env s = .ok Term.true) :
    «total_sound:ensures/3» e env s = .ok Term.true := by
  unfold «total_sound:requires/3» at requires
  obtain ⟨hm, ht⟩ := andAlso_true requires
  obtain ⟨v, hv⟩ := total_spec e ht env hm s
  unfold «total_sound:ensures/3» «returns?/3»
  simp [outcome_of_ok hv, bind, Except.bind]

theorem add_zero (e env s : Term)
    (requires : «add_zero:requires/3» e env s = .ok Term.true) :
    «add_zero:ensures/3» e env s = .ok Term.true := by
  unfold «add_zero:requires/3» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «add_zero:ensures/3»
  rw [outcome_congr (eval_add_zero e env s hi)]
  obtain ⟨o, ho⟩ := outcome_ret e env s
  simp [ho]

theorem mul_zero (e env s : Term)
    (requires : «mul_zero:requires/3» e env s = .ok Term.true) :
    «mul_zero:ensures/3» e env s = .ok Term.true := by
  unfold «mul_zero:requires/3» at requires
  obtain ⟨h1, ht⟩ := andAlso_true requires
  obtain ⟨hm, hi⟩ := andAlso_true h1
  obtain ⟨v, hv⟩ := total_spec e ht env hm s
  obtain ⟨n, rfl⟩ := integer_spec e hi env s _ _ hv
  have he : «eval/3» (.tuple #[.atom "op", .atom "mul", e, .tuple #[.atom "lit", .integer 0]])
      env s = .ok (R (.integer 0) s) := by
    rw [eval_op, hv, andThen_R]
    simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure,
      Lynx.Except.tryWith_ok]
  unfold «mul_zero:ensures/3»
  simp [outcome_of_ok he]

theorem replace_root (e n : Term) : «replace_root:ensures/2» e n = .ok Term.true := by
  simp [«replace_root:ensures/2», «replace/3»]

end CoreLaws
