module

public import Semantics.Core

@[expose] public section

/-!
The analyses of `Burnish.Core` are sound: what `integer?/1` and
`total?/1` claim of an expression holds in every environment. Apart
from `Semantics.Core`, as only the groups that reach the analyses have
them translated.
-/

namespace Semantics

-- Simp lists name what some cases of a split need and others do not.
set_option linter.unusedSimpArgs false

open Lynx
open Elixir.Burnish.Core

/-! The analyses are sound. -/

/-- What `integer?` claims: every value of the expression is an integer. -/
theorem integer_spec (x : Term) (h : «integer?/1» x = .ok Term.true) :
    ∀ env s v s', «eval/3» x env s = .ok (R v s') → ∃ n, v = .integer n := by
  induction x using «integer?/1».induct with
  | case1 value =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    simp only [eval_lit, Except.ok.injEq, Term.tuple.injEq] at hv
    simp at hv
    obtain ⟨rfl, -⟩ := hv
    exact int_of _ h
  | case2 a b iha ihb | case3 a b iha ihb | case4 a b iha ihb =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    rw [eval_op] at hv
    obtain ⟨x, s1, ea, hk⟩ := andThen_ok_R hv
    obtain ⟨y, s2, eb, hk⟩ := andThen_ok_R hk
    obtain ⟨m, rfl⟩ := iha ha env s x s1 ea
    obtain ⟨n, rfl⟩ := ihb hb env s1 y s2 eb
    simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure,
      Lynx.Except.tryWith_ok] at hk
    exact ⟨_, hk.1.symm⟩
  | case5 c t e iht ihe =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    obtain ⟨ht, he⟩ := andAlso_true h
    rw [eval_if] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    split at hk
    · exact iht ht env s1 v s' hk
    · exact ihe he env s1 v s' hk
  | case6 x n1 n2 n3 n4 n5 =>
    exfalso
    unfold «integer?/1» at h
    split at h <;> simp_all

theorem map_get_ret (m k : Term) (hm : Erlang.erlang.«is_map/1» m = .ok Term.true) :
    ∃ v, Elixir.Map.«get/2» m k = .ok v := by
  cases m <;> simp [Erlang.erlang.«is_map/1», Term.true, Term.false] at hm
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp

set_option hygiene false in
/-- An arithmetic operator on two total integer operands returns `w m n`. -/
local macro "int_total" iha:ident ihb:ident w:term : tactic => `(tactic| (
  simp only [«total?/1»] at h
  obtain ⟨h1, hib⟩ := andAlso_true h
  obtain ⟨h2, hia⟩ := andAlso_true h1
  obtain ⟨hta, htb⟩ := andAlso_true h2
  obtain ⟨va, ea⟩ := $iha hta
  obtain ⟨vb, eb⟩ := $ihb htb
  obtain ⟨m, rfl⟩ := integer_spec _ hia env Term.nil _ Term.nil (ea Term.nil)
  obtain ⟨n, rfl⟩ := integer_spec _ hib env Term.nil _ Term.nil (eb Term.nil)
  refine ⟨$w m n, fun s => ?_⟩
  rw [eval_op, ea, andThen_R, eb, andThen_R]
  simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]))

/-- What `total?` claims: in an environment that is a map, the expression
returns, making no calls, so the state is as it was, and its value is
the same in every state. -/
theorem total_const (x : Term) (h : «total?/1» x = .ok Term.true) (env : Term)
    (hm : Erlang.erlang.«is_map/1» env = .ok Term.true) :
    ∃ v, ∀ s, «eval/3» x env s = .ok (R v s) := by
  induction x using «total?/1».induct with
  | case1 value => exact ⟨value, fun s => by simp⟩
  | case2 name =>
    obtain ⟨v, hv⟩ := map_get_ret env name hm
    exact ⟨v, fun s => by simp [eval_var, hv, bind, Except.bind, pure, Except.pure]⟩
  | case3 a b iha ihb =>
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨va, ea⟩ := iha ha
    obtain ⟨vb, eb⟩ := ihb hb
    exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R, op_result (apply_eq va vb)]⟩
  | case4 a b iha ihb =>
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨va, ea⟩ := iha ha
    obtain ⟨vb, eb⟩ := ihb hb
    exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R, op_result (apply_ne va vb)]⟩
  | case5 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m + n))
  | case6 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m - n))
  | case7 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m * n))
  | case8 a ih =>
    simp only [«total?/1»] at h
    obtain ⟨v, ev⟩ := ih h
    exact ⟨_, fun s => by rw [eval_not, ev, andThen_R]⟩
  | case9 a b iha ihb =>
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨v, ev⟩ := iha ha
    obtain ⟨w, ew⟩ := ihb hb
    by_cases hv : truthy v
    · exact ⟨w, fun s => by rw [eval_and, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte, ew]⟩
    · exact ⟨v, fun s => by rw [eval_and, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte]⟩
  | case10 a b iha ihb =>
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨v, ev⟩ := iha ha
    obtain ⟨w, ew⟩ := ihb hb
    by_cases hv : truthy v
    · exact ⟨v, fun s => by rw [eval_or, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte]⟩
    · exact ⟨w, fun s => by rw [eval_or, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte, ew]⟩
  | case11 c t e ihc iht ihe =>
    simp only [«total?/1»] at h
    obtain ⟨h1, he⟩ := andAlso_true h
    obtain ⟨hc, ht⟩ := andAlso_true h1
    obtain ⟨v, ev⟩ := ihc hc
    obtain ⟨vt, et⟩ := iht ht
    obtain ⟨ve, ee⟩ := ihe he
    by_cases hv : truthy v
    · exact ⟨vt, fun s => by rw [eval_if, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte, et]⟩
    · exact ⟨ve, fun s => by rw [eval_if, ev, andThen_R]; simp only [hv, Bool.false_eq_true, ↓reduceIte, ee]⟩
  | case12 a b iha ihb | case13 a b iha ihb | case14 a b iha ihb | case15 a b iha ihb =>
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨va, ea⟩ := iha ha
    obtain ⟨vb, eb⟩ := ihb hb
    first
      | exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R]; exact op_result (apply_lt va vb)⟩
      | exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R]; exact op_result (apply_gt va vb)⟩
      | exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R]; exact op_result (apply_le va vb)⟩
      | exact ⟨_, fun s => by rw [eval_op, ea, andThen_R, eb, andThen_R]; exact op_result (apply_ge va vb)⟩
  | case16 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 =>
    exfalso
    unfold «total?/1» at h
    split at h
    all_goals first
      | exact n1 _ rfl | exact n2 _ rfl | exact n3 _ _ rfl | exact n4 _ _ rfl
      | exact n5 _ _ rfl | exact n6 _ _ rfl | exact n7 _ _ rfl | exact n8 _ rfl
      | exact n9 _ _ rfl | exact n10 _ _ rfl | exact n11 _ _ _ rfl
      | exact n12 _ _ rfl | exact n13 _ _ rfl | exact n14 _ _ rfl | exact n15 _ _ rfl
      | simp [pure, Except.pure, Term.true] at h

/-- What `total?` claims, in one state. -/
theorem total_spec (x : Term) (h : «total?/1» x = .ok Term.true) (env : Term)
    (hm : Erlang.erlang.«is_map/1» env = .ok Term.true) :
    ∀ s, ∃ v, «eval/3» x env s = .ok (R v s) := fun s =>
  let ⟨v, hv⟩ := total_const x h env hm
  ⟨v, hv s⟩

/-- `x + 0 → x` keeps evaluation exactly, for `x` whose values are integers. -/
theorem eval_add_zero (e env s : Term) (hi : «integer?/1» e = .ok Term.true) :
    «eval/3» (.tuple #[.atom "op", .atom "add", e, .tuple #[.atom "lit", .integer 0]]) env s =
      «eval/3» e env s := by
  rw [eval_op]
  apply andThen_self
  intro v s1 he
  obtain ⟨n, rfl⟩ := integer_spec e hi env s _ _ he
  simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]

end Semantics
