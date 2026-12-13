module

public import Elixir.Burnish.MeaningLawsTest
public import Semantics.Core
public import Terms

@[expose] public section

/-!
Each form `Burnish.Lower` gives a core term other than itself means, in
Elixir, what that term evaluates to: run over its operands' outcomes in
Elixir's order, Elixir's own form gives the outcome of the term.

`outcome/3` turns a raise into a value, a triple, which no form takes
for a result, so a caught raise passes through the rest of an
evaluation untouched, as the raise itself would (`caught_andThen`).
Each law can then state its core term's evaluation with `andThen` and
compare it with the form branch by branch.
-/

namespace MeaningLaws

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.MeaningLawsTest
open Elixir.Burnish.Test.Outcome
open Semantics

/-- What `outcome/3` makes of an evaluation: a raise becomes a value. -/
def caught (r : Except Exception Term) : Except Exception Term :=
  Lynx.Except.tryWith r (fun v => pure v) fun e =>
    pure (Term.tuple #[.atom "not_an_expression", Exception.classTerm e, Exception.reason e])

theorem outcome_eq (x env s : Term) : «outcome/3» x env s = caught («eval/3» x env s) := rfl

@[simp] theorem caught_ok (t : Term) : caught (.ok t) = .ok t := by
  simp [caught, Lynx.Except.tryWith_ok, pure, Except.pure]

/-- The falsy values are `false` and `nil`. -/
theorem falsy_cases {v : Term}
    (h : v.isMember [Term.atom "false", Term.atom "nil"] = Term.atom "true") :
    v = .atom "false" ∨ v = .atom "nil" := by
  by_cases hf : v = .atom "false"
  · exact .inl hf
  · by_cases hn : v = .atom "nil"
    · exact .inr hn
    · exfalso
      simp [Term.isMember, hf, hn] at h

/-- What `cond` tests a clause's condition with: neither `nil` nor
`false`, which is truthiness. -/
theorem cond_test (x : Term) :
    Except.andAlso (Erlang.erlang.«/=/2» x (.atom "nil")) (Erlang.erlang.«/=/2» x (.atom "false")) =
      .ok (if truthy x then Term.true else Term.false) := by
  by_cases hn : x = .atom "nil"
  · subst hn; simp [Erlang.erlang.«/=/2», truthy, Term.isMember, Except.andAlso, Term.true, Term.false]
  · by_cases hf : x = .atom "false"
    · subst hf
      simp [Erlang.erlang.«/=/2», truthy, Term.isMember, Except.andAlso, Term.true, Term.false]
    · simp [Erlang.erlang.«/=/2», truthy, Term.isMember, Except.andAlso, Term.true, Term.false, hn, hf]

/-- An outcome goes on as the evaluation it catches does. -/
theorem caught_andThen {r : Except Exception Term} (nx : NX r)
    (k : Term → Term → Except Exception Term) :
    caught (andThen r k) = andThen (caught r) (fun v s => caught (k v s)) := by
  rcases returned_or_not r with ⟨v, s, rfl⟩ | n
  · simp [caught, Lynx.Except.tryWith_ok, pure, Except.pure]
  · rw [andThen_pass n]
    cases r with
    | ok t =>
      have h : caught (.ok t) = .ok t := by simp [caught, Lynx.Except.tryWith_ok, pure, Except.pure]
      rw [h, andThen_pass n]
    | error e =>
      have ne : e ≠ .exhausted := fun h => nx (by rw [h])
      have h : caught (.error e) =
          .ok (Term.tuple #[.atom "not_an_expression", Exception.classTerm e, Exception.reason e]) := by
        simp [caught, Lynx.Except.tryWith_error _ _ _ ne, pure, Except.pure]
      rw [h, andThen_pass]
      intro v s he
      simp [R] at he

/-- The fall-through `if`, `!`, `&&` and `||` translate to, on `x`. -/
local macro "truthy_split" : tactic => `(tactic| (
  try dsimp only
  simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
  split
  · next h =>
    simp [falsy_of_member h, bind, Except.bind, pure, Except.pure]
    try (rcases falsy_cases h with h' | h' <;> simp [h', Erlang.erlang.«=:=/2», Lynx.Except.tryWith_ok])
  · next h => simp [truthy_of_not_member h, bind, Except.bind, pure, Except.pure]))

theorem unless_else_lowers (c t e env s : Term) :
    «unless_else_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «unless_else/5» c t e env s =
      «outcome/3» (.tuple #[.atom "if", .tuple #[.atom "not", c], t, e]) env s := by
    rw [outcome_eq, eval_if, eval_not, andThen_assoc, caught_andThen (eval_nx _ _ _)]
    simp only [«unless_else/5», outcome_eq, andThen]
    congr 1
    funext g
    split
    · truthy_split
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", .tuple #[.atom "not", c], t, e]) env s
  simp [«unless_else_lowers:ensures/5», h, hv]

theorem if_then_lowers (c t env s : Term) :
    «if_then_lowers:ensures/4» c t env s = .ok Term.true := by
  have h : «if_then/4» c t env s = «outcome/3» (.tuple #[.atom "if", c, t, .tuple #[.atom "lit", .atom "nil"]]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«if_then/4», outcome_eq, andThen]
    congr 1
    funext g
    split
    · truthy_split
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, .tuple #[.atom "lit", .atom "nil"]]) env s
  simp [«if_then_lowers:ensures/4», h, hv]

theorem unless_then_lowers (c t env s : Term) :
    «unless_then_lowers:ensures/4» c t env s = .ok Term.true := by
  have h : «unless_then/4» c t env s = «outcome/3» (.tuple #[.atom "if", .tuple #[.atom "not", c], t, .tuple #[.atom "lit", .atom "nil"]]) env s := by
    rw [outcome_eq, eval_if, eval_not, andThen_assoc, caught_andThen (eval_nx _ _ _)]
    simp only [«unless_then/4», outcome_eq, andThen]
    congr 1
    funext g
    split
    · truthy_split
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", .tuple #[.atom "not", c], t, .tuple #[.atom "lit", .atom "nil"]]) env s
  simp [«unless_then_lowers:ensures/4», h, hv]

theorem cond_true_lowers (c t e env s : Term) :
    «cond_true_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «cond_true/5» c t e env s = «outcome/3» (.tuple #[.atom "if", c, t, e]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«cond_true/5», outcome_eq, andThen]
    congr 1
    funext g
    split
    · next x s1 =>
      simp only [cond_test, Lynx.Except.tryWith_ok]
      cases truthy x <;> simp [Term.true, Term.false]
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, e]) env s
  simp [«cond_true_lowers:ensures/5», h, hv]

/-- What the `cond` of more conditions picks the second clause by: a
result whose value is truthy. -/
theorem picks_R (y s : Term) :
    «picks?/1» (R y s) = .ok (if truthy y then Term.true else Term.false) := by
  unfold «picks?/1»
  by_cases hn : y = .atom "nil"
  · subst hn
    simp [Lynx.Except.guard_eq, truthy, Term.isMember, Term.true, Term.false, pure, Except.pure]
  · by_cases hf : y = .atom "false"
    · subst hf
      simp [Lynx.Except.guard_eq, truthy, Term.isMember, Term.true, Term.false, pure, Except.pure]
    · simp [Lynx.Except.guard_eq, truthy, Term.isMember, Term.true, Term.false, pure, Except.pure,
        hn, hf]

theorem picks_other {o : Term} (n : ∀ v s, o ≠ R v s) : «picks?/1» o = .ok Term.false := by
  unfold «picks?/1»
  split
  · next y s => exact absurd rfl (n y s)
  · rfl

theorem returned_R (y s : Term) : «returned?/1» (R y s) = .ok Term.true := rfl

theorem returned_other {o : Term} (n : ∀ v s, o ≠ R v s) : «returned?/1» o = .ok Term.false := by
  unfold «returned?/1»
  split
  · next y s => exact absurd rfl (n y s)
  · rfl

theorem cond_three_lowers (c1 t1 c2 t2 e env s : Term) :
    «cond_three_lowers:ensures/7» c1 t1 c2 t2 e env s = .ok Term.true := by
  have h : «cond_three/7» c1 t1 c2 t2 e env s =
      «outcome/3» (.tuple #[.atom "if", c1, t1, .tuple #[.atom "if", c2, t2, e]]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«cond_three/7», outcome_eq, andThen]
    congr 1
    funext g
    split
    · next x s1 =>
      obtain ⟨o, ho⟩ := outcome_ret c2 env s1
      rw [outcome_eq] at ho
      simp only [cond_test, Lynx.Except.guard_eq]
      cases hx : truthy x
      · simp only [Bool.false_eq_true, ite_false]
        rw [eval_if, caught_andThen (eval_nx _ _ _)]
        rcases returned_or_not (caught («eval/3» c2 env s1)) with ⟨y, s2, hy⟩ | n
        · simp only [hy, andThen_R, bind, Except.bind, Lynx.Except.tryWith_ok, Term.false]
          simp only [picks_R, returned_R]
          cases hy' : truthy y <;>
            simp [hy', Term.true, Term.false, bind, Except.bind, pure, Except.pure,
              Lynx.Except.tryWith_ok, Erlang.erlang.«element/2»]
        · have n' : ∀ v s, o ≠ R v s := fun v s h => n v s (by rw [ho, h])
          rw [andThen_pass n, ho]
          simp [picks_other n', returned_other n', Term.false, bind, Except.bind, pure,
            Except.pure, Lynx.Except.tryWith_ok]
      · simp [Term.true, ho, bind, Except.bind]
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c1, t1, .tuple #[.atom "if", c2, t2, e]]) env s
  simp [«cond_three_lowers:ensures/7», h, hv]

/-- A `case` on a boolean picks the branch the `if` does. -/
theorem case_true_false_lowers (c t e env s : Term)
    (requires : «case_true_false_lowers:requires/5» c t e env s = .ok Term.true) :
    «case_true_false_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «case_true_false/5» c t e env s = «outcome/3» (.tuple #[.atom "if", c, t, e]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«case_true_false_lowers:requires/5», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«case_true_false/5», outcome_eq, andThen]
    -- The subject's outcome, as both sides go on from it: a raise
    -- passes, a boolean picks the same branch, and anything else falls
    -- through on both.
    generalize caught («eval/3» c env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;> simp [truthy, Term.isMember]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, e]) env s
  simp [«case_true_false_lowers:ensures/5», h, hv]

theorem case_false_true_lowers (c t e env s : Term)
    (requires : «case_false_true_lowers:requires/5» c t e env s = .ok Term.true) :
    «case_false_true_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «case_false_true/5» c t e env s = «outcome/3» (.tuple #[.atom "if", c, t, e]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«case_false_true_lowers:requires/5», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«case_false_true/5», outcome_eq, andThen]
    generalize caught («eval/3» c env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;> simp [truthy, Term.isMember]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, e]) env s
  simp [«case_false_true_lowers:ensures/5», h, hv]

theorem case_true_wild_lowers (c t e env s : Term)
    (requires : «case_true_wild_lowers:requires/5» c t e env s = .ok Term.true) :
    «case_true_wild_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «case_true_wild/5» c t e env s = «outcome/3» (.tuple #[.atom "if", c, t, e]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«case_true_wild_lowers:requires/5», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«case_true_wild/5», outcome_eq, andThen]
    generalize caught («eval/3» c env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;> simp [truthy, Term.isMember]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, e]) env s
  simp [«case_true_wild_lowers:ensures/5», h, hv]

theorem case_false_wild_lowers (c t e env s : Term)
    (requires : «case_false_wild_lowers:requires/5» c t e env s = .ok Term.true) :
    «case_false_wild_lowers:ensures/5» c t e env s = .ok Term.true := by
  have h : «case_false_wild/5» c t e env s = «outcome/3» (.tuple #[.atom "if", c, t, e]) env s := by
    rw [outcome_eq, eval_if, caught_andThen (eval_nx _ _ _)]
    simp only [«case_false_wild_lowers:requires/5», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«case_false_wild/5», outcome_eq, andThen]
    generalize caught («eval/3» c env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;> simp [truthy, Term.isMember]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if", c, t, e]) env s
  simp [«case_false_wild_lowers:ensures/5», h, hv]

/-- `==` with an atom holds of that atom alone. -/
theorem eval_eq_lit (c env s v : Term) :
    «eval/3» (.tuple ⟨[.atom "op", .atom "eq", c, .tuple ⟨[.atom "lit", v]⟩]⟩) env s =
      andThen («eval/3» c env s) fun x s1 =>
        .ok (R (if Term.equal (Term.fuel x v) x v then Term.true else Term.false) s1) := by
  rw [eval_op]
  apply andThen_congr
  intro x s1 _
  rw [eval_lit, andThen_R, op_result (apply_eq _ _)]

/-- An atom or a bitstring is equal, and exactly equal, only to itself:
the values a `case` clause for it matches are the ones `==` accepts. -/
theorem single_of_requires {a : Term}
    (h : Lynx.Except.orElse
      (Lynx.Except.orElse (Erlang.erlang.«is_atom/1» a) (Erlang.erlang.«is_binary/1» a))
      (Erlang.erlang.«=:=/2» a .nil) = .ok Term.true) (x : Term) :
    (Term.compare (Term.fuel x a) x a = .eq ↔ x = a) ∧
      (Term.compareExact (Term.fuel x a) x a = .eq ↔ x = a) := by
  cases a <;> simp_all [Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1», Term.true,
    Term.false, Erlang.erlang.«=:=/2»] <;>
    exact ⟨Terms.compare_eq_bitstring _ _ _ _, Terms.compareExact_eq_bitstring _ _ _ _⟩

/-- A `case` on an atom, a string or `[]` and a wildcard picks the
branch the `if` on `==` does. -/
theorem case_atom_lowers (c a t e env s : Term)
    (requires : «case_atom_lowers:requires/6» c a t e env s = .ok Term.true) :
    «case_atom_lowers:ensures/6» c a t e env s = .ok Term.true := by
  simp only [«case_atom_lowers:requires/6»] at requires
  have single := single_of_requires requires
  have h : «case_atom/6» c a t e env s =
      «outcome/3» (.tuple #[.atom "if",
        .tuple #[.atom "op", .atom "eq", c, .tuple #[.atom "lit", a]], t, e]) env s := by
    rw [outcome_eq, eval_if, eval_eq_lit, andThen_assoc, caught_andThen (eval_nx _ _ _)]
    simp only [«case_atom/6», outcome_eq, andThen]
    congr 1
    funext g
    split
    · next x s1 =>
      by_cases hx : x = a
      · subst hx
        simp [truthy, Term.isMember, Term.true, R, andThen, Erlang.erlang.«=:=/2»,
          Lynx.Except.tryWith_ok]
      · simp [hx, (single x).1, (single x).2, truthy, Term.isMember, Term.false, R, andThen,
          Erlang.erlang.«=:=/2», Lynx.Except.tryWith_ok]
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "if",
    .tuple #[.atom "op", .atom "eq", c, .tuple #[.atom "lit", a]], t, e]) env s
  simp [«case_atom_lowers:ensures/6», h, hv]

/-- `is_nil(a)` is `a == nil`. -/
theorem nil_check_lowers (a env s : Term) : «nil_check_lowers:ensures/3» a env s = .ok Term.true := by
  have h : «nil_check/3» a env s =
      «outcome/3» (.tuple #[.atom "op", .atom "eq", a, .tuple #[.atom "lit", .atom "nil"]]) env s := by
    rw [outcome_eq, eval_eq_lit, caught_andThen (eval_nx _ _ _)]
    simp only [«nil_check/3», outcome_eq, andThen]
    congr 1
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "op", .atom "eq", a,
    .tuple #[.atom "lit", .atom "nil"]]) env s
  simp [«nil_check_lowers:ensures/3», h, hv]

/-- `and`, `or` and `not` on a boolean are `&&`, `||` and `!`. -/
theorem strict_and_lowers (a b env s : Term)
    (requires : «strict_and_lowers:requires/4» a b env s = .ok Term.true) :
    «strict_and_lowers:ensures/4» a b env s = .ok Term.true := by
  have h : «strict_and/4» a b env s = «outcome/3» (.tuple #[.atom "and", a, b]) env s := by
    rw [outcome_eq, eval_and, caught_andThen (eval_nx _ _ _)]
    simp only [«strict_and_lowers:requires/4», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«strict_and/4», outcome_eq, andThen]
    generalize caught («eval/3» a env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;>
          simp [truthy, Term.isMember, Lynx.Except.andAlso, Lynx.Except.orElse,
            Erlang.erlang.«not/1», Term.true, Term.false]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "and", a, b]) env s
  simp [«strict_and_lowers:ensures/4», h, hv]

theorem strict_or_lowers (a b env s : Term)
    (requires : «strict_or_lowers:requires/4» a b env s = .ok Term.true) :
    «strict_or_lowers:ensures/4» a b env s = .ok Term.true := by
  have h : «strict_or/4» a b env s = «outcome/3» (.tuple #[.atom "or", a, b]) env s := by
    rw [outcome_eq, eval_or, caught_andThen (eval_nx _ _ _)]
    simp only [«strict_or_lowers:requires/4», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«strict_or/4», outcome_eq, andThen]
    generalize caught («eval/3» a env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;>
          simp [truthy, Term.isMember, Lynx.Except.andAlso, Lynx.Except.orElse,
            Erlang.erlang.«not/1», Term.true, Term.false]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "or", a, b]) env s
  simp [«strict_or_lowers:ensures/4», h, hv]

theorem strict_not_lowers (a env s : Term)
    (requires : «strict_not_lowers:requires/3» a env s = .ok Term.true) :
    «strict_not_lowers:ensures/3» a env s = .ok Term.true := by
  have h : «strict_not/3» a env s = «outcome/3» (.tuple #[.atom "not", a]) env s := by
    rw [outcome_eq, eval_not, caught_andThen (eval_nx _ _ _)]
    simp only [«strict_not_lowers:requires/3», «boolean_outcome?/3», outcome_eq] at requires
    simp only [«strict_not/3», outcome_eq, andThen]
    generalize caught («eval/3» a env s) = r at requires ⊢
    cases r with
    | error err => rfl
    | ok g =>
      simp only [bind, Except.bind] at requires ⊢
      split
      · next x s1 =>
        rcases bool_of _ requires with rfl | rfl <;>
          simp [truthy, Term.isMember, Lynx.Except.andAlso, Lynx.Except.orElse,
            Erlang.erlang.«not/1», Term.true, Term.false]
      · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "not", a]) env s
  simp [«strict_not_lowers:ensures/3», h, hv]

theorem and_also_lowers (a b env s : Term) :
    «and_also_lowers:ensures/4» a b env s = .ok Term.true := by
  have h : «and_also/4» a b env s = «outcome/3» (.tuple #[.atom "and", a, b]) env s := by
    rw [outcome_eq, eval_and, caught_andThen (eval_nx _ _ _)]
    simp only [«and_also/4», outcome_eq, andThen]
    congr 1
    funext g
    split
    · truthy_split
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "and", a, b]) env s
  simp [«and_also_lowers:ensures/4», h, hv]

theorem or_else_lowers (a b env s : Term) :
    «or_else_lowers:ensures/4» a b env s = .ok Term.true := by
  have h : «or_else/4» a b env s = «outcome/3» (.tuple #[.atom "or", a, b]) env s := by
    rw [outcome_eq, eval_or, caught_andThen (eval_nx _ _ _)]
    simp only [«or_else/4», outcome_eq, andThen]
    congr 1
    funext g
    split
    · truthy_split
    · split <;> simp_all
  obtain ⟨v, hv⟩ := outcome_ret (.tuple #[.atom "or", a, b]) env s
  simp [«or_else_lowers:ensures/4», h, hv]

end MeaningLaws
