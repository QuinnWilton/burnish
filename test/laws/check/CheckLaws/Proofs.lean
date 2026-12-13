module

public import Elixir.Burnish.Check
public import Elixir.Burnish.CheckLawsTest
public import Semantics.Core
public import Analyses
public import Lowering
public import Elixir.Burnish.Rewrite

@[expose] public section

/-!
`Burnish.Check.check/2` is sound: whatever steps the untrusted engine
hands it, an expression it accepts evaluates as the original does.

Each rule keeps evaluation where its side condition holds
(`rewrite_spec`). `replace_congr` lifts that to the rule's place in the
expression (`step_spec`), and induction over the steps finishes it
(`check_spec`). Every side condition is also shown to return a boolean,
so the checker never raises on what the engine sends.

`if_same` compares its branches with `===`, which is not equality of
Lean terms: two maps with their keys in different orders are `=:=`.
Lynx's `eq_of_canonical` bridges the two for canonical terms, so every
expression the checker builds is shown canonical too.
-/

namespace CheckLaws

-- Simp lists name what some cases of a split need and others do not.
set_option linter.unusedSimpArgs false

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.Check
open Elixir.Burnish.CheckLawsTest
open Elixir.Burnish.Test.Outcome
open Semantics

/-! Side conditions are booleans. -/

theorem is_integer_bool (x : Term) : IsBool (Erlang.erlang.«is_integer/1» x) := by
  cases x <;> simp [IsBool, Erlang.erlang.«is_integer/1»]

theorem exact_bool (x y : Term) : IsBool (Erlang.erlang.«=:=/2» x y) := by
  simp only [IsBool, Erlang.erlang.«=:=/2»]
  split <;> simp

theorem integer_bool (x : Term) : IsBool («integer?/1» x) := by
  induction x using «integer?/1».induct with
  | case1 value => simpa [«integer?/1»] using is_integer_bool value
  | case2 a b iha ihb => simpa [«integer?/1»] using andAlso_bool (bb := true) iha ihb
  | case3 a b iha ihb => simpa [«integer?/1»] using andAlso_bool (bb := true) iha ihb
  | case4 a b iha ihb => simpa [«integer?/1»] using andAlso_bool (bb := true) iha ihb
  | case5 c t e iht ihe => simpa [«integer?/1»] using andAlso_bool (bb := true) iht ihe
  | case6 x n1 n2 n3 n4 n5 =>
    unfold «integer?/1»
    split
    all_goals first
      | exact (n1 _ rfl).elim | exact (n2 _ _ rfl).elim | exact (n3 _ _ rfl).elim
      | exact (n4 _ _ rfl).elim | exact (n5 _ _ _ rfl).elim
      | simp [IsBool, pure, Except.pure, Term.false]

theorem total_bool (x : Term) : IsBool («total?/1» x) := by
  induction x using «total?/1».induct with
  | case1 value => simp [«total?/1», IsBool, pure, Except.pure, Term.true]
  | case2 name => simp [«total?/1», IsBool, pure, Except.pure, Term.true]
  | case3 a b iha ihb | case4 a b iha ihb =>
    simpa [«total?/1»] using andAlso_bool (bb := true) iha ihb
  | case5 a b iha ihb | case6 a b iha ihb | case7 a b iha ihb =>
    simpa [«total?/1»] using andAlso_bool (bb := true)
      (andAlso_bool (bb := true) (andAlso_bool (bb := true) iha ihb) (integer_bool a)) (integer_bool b)
  | case8 a ih => simpa [«total?/1»] using ih
  | case9 a b iha ihb | case10 a b iha ihb =>
    simpa [«total?/1»] using andAlso_bool (bb := true) iha ihb
  | case11 c t e ihc iht ihe =>
    simpa [«total?/1»] using andAlso_bool (bb := true) (andAlso_bool (bb := true) ihc iht) ihe
  | case12 a b iha ihb | case13 a b iha ihb | case14 a b iha ihb | case15 a b iha ihb =>
    simpa [«total?/1»] using andAlso_bool (bb := true) iha ihb
  | case16 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 =>
    unfold «total?/1»
    split
    all_goals first
      | exact (n1 _ rfl).elim | exact (n2 _ rfl).elim | exact (n3 _ _ rfl).elim
      | exact (n4 _ _ rfl).elim | exact (n5 _ _ rfl).elim | exact (n6 _ _ rfl).elim
      | exact (n7 _ _ rfl).elim | exact (n8 _ rfl).elim | exact (n9 _ _ rfl).elim
      | exact (n10 _ _ rfl).elim | exact (n11 _ _ _ rfl).elim
      | exact (n12 _ _ rfl).elim | exact (n13 _ _ rfl).elim | exact (n14 _ _ rfl).elim
      | exact (n15 _ _ rfl).elim
      | simp [IsBool, pure, Except.pure, Term.false]

theorem boolean_bool (x : Term) : IsBool («boolean?/1» x) := by
  induction x using «boolean?/1».induct with
  | case1 value => simpa [«boolean?/1»] using is_boolean_bool value
  | case2 a b | case3 a b | case4 a => simp [«boolean?/1», IsBool, pure, Except.pure, Term.true]
  | case5 a b iha ihb | case6 a b iha ihb =>
    simpa [«boolean?/1»] using andAlso_bool (bb := true) iha ihb
  | case7 c t e iht ihe => simpa [«boolean?/1»] using andAlso_bool (bb := true) iht ihe
  | case8 code => simpa [«boolean?/1»] using returns_bool code
  | case9 a b | case10 a b | case11 a b | case12 a b =>
    simp [«boolean?/1», IsBool, pure, Except.pure, Term.true]
  | case13 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 =>
    unfold «boolean?/1»
    split
    all_goals first
      | exact (n1 _ rfl).elim | exact (n2 _ _ rfl).elim | exact (n3 _ _ rfl).elim
      | exact (n4 _ rfl).elim | exact (n5 _ _ rfl).elim | exact (n6 _ _ rfl).elim
      | exact (n7 _ _ _ rfl).elim | exact (n8 _ rfl).elim
      | exact (n9 _ _ rfl).elim | exact (n10 _ _ rfl).elim | exact (n11 _ _ rfl).elim
      | exact (n12 _ _ rfl).elim
      | simp [IsBool, pure, Except.pure, Term.false]

/-- What `boolean?` claims: every value of the expression is a boolean. -/
theorem boolean_spec (x : Term) (h : «boolean?/1» x = .ok Term.true) :
    ∀ env s v s', «eval/3» x env s = .ok (R v s') → v = .atom "true" ∨ v = .atom "false" := by
  induction x using «boolean?/1».induct with
  | case1 value =>
    intro env s v s' hv
    simp only [«boolean?/1»] at h
    simp only [eval_lit, Except.ok.injEq, Term.tuple.injEq] at hv
    simp at hv
    obtain ⟨rfl, -⟩ := hv
    exact bool_of _ h
  | case2 a b =>
    intro env s v s' hv
    rw [eval_op] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    obtain ⟨y, s2, -, hk⟩ := andThen_ok_R hk
    rw [op_result (apply_eq x y)] at hk
    simp only [Except.ok.injEq, Term.tuple.injEq] at hk
    simp at hk
    obtain ⟨rfl, -⟩ := hk
    split <;> simp [Term.true, Term.false]
  | case3 a b =>
    intro env s v s' hv
    rw [eval_op] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    obtain ⟨y, s2, -, hk⟩ := andThen_ok_R hk
    rw [op_result (apply_ne x y)] at hk
    simp only [Except.ok.injEq, Term.tuple.injEq] at hk
    simp at hk
    obtain ⟨rfl, -⟩ := hk
    split <;> simp [Term.true, Term.false]
  | case4 a =>
    intro env s v s' hv
    rw [eval_not] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    simp only [Except.ok.injEq, Term.tuple.injEq] at hk
    simp at hk
    obtain ⟨rfl, -⟩ := hk
    split <;> simp
  | case5 a b iha ihb =>
    intro env s v s' hv
    simp only [«boolean?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    rw [eval_and] at hv
    obtain ⟨x, s1, ea, hk⟩ := andThen_ok_R hv
    split at hk
    · exact ihb hb env s1 v s' hk
    · simp only [Except.ok.injEq, Term.tuple.injEq] at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact iha ha env s x s1 ea
  | case6 a b iha ihb =>
    intro env s v s' hv
    simp only [«boolean?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    rw [eval_or] at hv
    obtain ⟨x, s1, ea, hk⟩ := andThen_ok_R hv
    split at hk
    · simp only [Except.ok.injEq, Term.tuple.injEq] at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact iha ha env s x s1 ea
    · exact ihb hb env s1 v s' hk
  | case7 c t e iht ihe =>
    intro env s v s' hv
    simp only [«boolean?/1»] at h
    obtain ⟨ht, he⟩ := andAlso_true h
    rw [eval_if] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    split at hk
    · exact iht ht env s1 v s' hk
    · exact ihe he env s1 v s' hk
  | case8 code =>
    intro env s v s' hv
    simp only [«boolean?/1»] at h
    rw [eval_call] at hv
    exact call_bool code env s v s' h hv
  | case9 a b | case10 a b | case11 a b | case12 a b =>
    intro env s v s' hv
    rw [eval_op] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    obtain ⟨y, s2, -, hk⟩ := andThen_ok_R hk
    first
      | rw [op_result (apply_lt x y)] at hk | rw [op_result (apply_gt x y)] at hk
      | rw [op_result (apply_le x y)] at hk | rw [op_result (apply_ge x y)] at hk
    simp only [Except.ok.injEq, Term.tuple.injEq] at hk
    simp at hk
    obtain ⟨rfl, -⟩ := hk
    split <;> simp [Term.true, Term.false]
  | case13 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 =>
    exfalso
    unfold «boolean?/1» at h
    split at h
    all_goals first
      | exact n1 _ rfl | exact n2 _ _ rfl | exact n3 _ _ rfl | exact n4 _ rfl
      | exact n5 _ _ rfl | exact n6 _ _ rfl | exact n7 _ _ _ rfl | exact n8 _ rfl
      | exact n9 _ _ rfl | exact n10 _ _ rfl | exact n11 _ _ rfl | exact n12 _ _ rfl
      | simp [pure, Except.pure, Term.true, Term.false] at h

/-! Canonical terms. -/

@[simp] theorem canonical_tuple_iff (es : Array Term) :
    Term.Canonical (.tuple es) ↔ ∀ x ∈ es.toList, Term.Canonical x := by
  constructor
  · intro h
    cases h with
    | tuple _ hx => exact fun x m => hx x (Array.mem_def.mpr m)
  · exact fun h => .tuple _ fun x m => h x (Array.mem_def.mp m)

@[simp] theorem canonical_atom (s : String) : Term.Canonical (.atom s) := .atom s

@[simp] theorem canonical_integer (n : Int) : Term.Canonical (.integer n) := .integer n

/-- One step of `at/2` into a child: what holds of the child holds of the
parent, with the parent rebuilt around the child's replacement. -/
local macro "at_child" ih:ident : tactic => `(tactic| (
  intro hc
  rcases $ih (by simp_all) with he | ⟨s, hs, hcs, hr, hn⟩
  · left; simpa [«at/2»] using he
  · right
    refine ⟨s, by simpa [«at/2»] using hs, hcs,
      by simp [«replace/3», hr, bind, Except.bind, pure, Except.pure], fun n hn' => ?_⟩
    obtain ⟨t', ht', hct'⟩ := hn n hn'
    simp only [«replace/3», ht', bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      exists_eq_left']
    simp_all))

/-! `at/2` finds a subterm that `replace/3` puts back as it was. -/

theorem at_spec (t p : Term) : Term.Canonical t →
    «at/2» t p = .ok (.atom "error") ∨
    ∃ s, «at/2» t p = .ok (.tuple #[.atom "ok", s]) ∧ Term.Canonical s ∧
      «replace/3» t p s = .ok t ∧
      ∀ n, Term.Canonical n → ∃ t', «replace/3» t p n = .ok t' ∧ Term.Canonical t' := by
  induction t, p using «at/2».induct with
  | case1 t =>
    intro hc
    right
    exact ⟨t, by simp [«at/2», pure, Except.pure], hc, by simp [«replace/3», pure, Except.pure],
      fun n hn => ⟨n, by simp [«replace/3», pure, Except.pure], hn⟩⟩
  | case2 _ _ _ _ ih => at_child ih
  | case3 _ _ _ _ ih => at_child ih
  | case4 _ _ ih => at_child ih
  | case5 _ _ _ ih => at_child ih
  | case6 _ _ _ ih => at_child ih
  | case7 _ _ _ ih => at_child ih
  | case8 _ _ _ ih => at_child ih
  | case9 _ _ _ _ ih => at_child ih
  | case10 _ _ _ _ ih => at_child ih
  | case11 _ _ _ _ ih => at_child ih
  | case12 _ _ _ ih => at_child ih
  | case13 _ _ _ ih => at_child ih
  | case14 _ _ _ _ ih => at_child ih
  | case15 _ _ _ _ ih => at_child ih
  | case16 _ _ _ ih => at_child ih
  | case17 _ _ _ ih => at_child ih
  | case18 _ _ ih => at_child ih
  | case19 t p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 =>
    intro _
    left
    unfold «at/2»
    split
    all_goals first
      | exact (n0 rfl).elim | exact (n1 _ _ _ _ rfl rfl).elim | exact (n2 _ _ _ _ rfl rfl).elim
      | exact (n3 _ _ rfl rfl).elim | exact (n4 _ _ _ rfl rfl).elim | exact (n5 _ _ _ rfl rfl).elim
      | exact (n6 _ _ _ rfl rfl).elim | exact (n7 _ _ _ rfl rfl).elim
      | exact (n8 _ _ _ _ rfl rfl).elim | exact (n9 _ _ _ _ rfl rfl).elim
      | exact (n10 _ _ _ _ rfl rfl).elim
      | exact (n11 _ _ _ rfl rfl).elim | exact (n12 _ _ _ rfl rfl).elim
      | exact (n13 _ _ _ _ rfl rfl).elim | exact (n14 _ _ _ _ rfl rfl).elim
      | exact (n15 _ _ _ rfl rfl).elim | exact (n16 _ _ _ rfl rfl).elim
      | exact (n17 _ _ rfl rfl).elim
      | rfl

/-! Each rule keeps evaluation where its side condition holds. -/

/-- A rule that picks by a literal's truthiness returns the pick. -/
local macro "pick_truthy" : tactic => `(tactic| (
  dsimp only
  simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
  split
  · next h => simp [falsy_of_member h, bind, Except.bind, pure, Except.pure]
  · next h => simp [truthy_of_not_member h, bind, Except.bind, pure, Except.pure]))

/-- Evaluation in an environment that is a map: the only kind the laws
consider, as a variable's value is read from a map. -/
abbrev MapEnv (env : Term) : Prop := Erlang.erlang.«is_map/1» env = .ok Term.true

/-- Two expressions evaluate alike in every map environment and every
state: the same result, after the same calls. -/
abbrev Kept (s s2 : Term) : Prop :=
  ∀ env, MapEnv env → ∀ st, «eval/3» s env st = «eval/3» s2 env st

/-- What a rule gives for `s`: nothing, or a canonical term that
evaluates as `s` does. -/
abbrev Spec (s : Term) (r : Except Exception Term) : Prop :=
  r = .ok (.atom "error") ∨
    ∃ s2, r = .ok (.tuple #[.atom "ok", s2]) ∧ Term.Canonical s2 ∧ Kept s s2

/-! Binders: an environment is a map, and a `case` or a clause puts
values into it. -/

/-- A catch-all clause's hypothesis that an earlier clause did not
match, applied to the clause it did. -/
local macro "excluded" h:ident : tactic => `(tactic| first
  | exact $h rfl | exact $h _ rfl | exact $h _ _ rfl | exact $h _ _ _ rfl
  | exact $h rfl rfl | exact $h _ rfl rfl | exact $h _ _ rfl rfl | exact $h _ _ _ rfl rfl
  | exact $h _ _ _ _ rfl rfl)

theorem map_env {env : Term} (h : MapEnv env) : ∃ e, env = .map e := by
  cases env <;> simp_all [MapEnv, Erlang.erlang.«is_map/1», Term.true, Term.false]

@[simp] theorem map_is_map (e : List (Term × Term)) : MapEnv (.map e) := by
  simp [MapEnv, Erlang.erlang.«is_map/1»]

theorem map_get (e : List (Term × Term)) (q : Term) :
    Elixir.Map.«get/2» (.map e) q = .ok ((Term.mapLookup e q).getD (.atom "nil")) := by
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only [Term.getMapKeys_single]
  cases h : Term.mapLookup e q <;> simp [h, pure, Except.pure]

@[simp] theorem map_put (k v : Term) (e : List (Term × Term)) :
    Erlang.maps.«put/3» k v (.map e) = .ok (.map (Term.mapPut k v e)) := rfl

@[simp] theorem match_pvar (n v : Term) (e : List (Term × Term)) :
    «match/3» (.tuple ⟨[.atom "pvar", n]⟩) v (.map e) =
      .ok (.tuple ⟨[.atom "ok", .map (Term.mapPut n v e)]⟩) := by
  rw [«match/3».eq_def]; rfl

theorem exact_true_iff (x y : Term) :
    Erlang.erlang.«=:=/2» x y = .ok (.atom "true") ↔ Term.compareExact (Term.fuel x y) x y = .eq := by
  simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide]
  split <;> simp_all [Term.true, Term.false]

theorem exact_false_iff (x y : Term) :
    Erlang.erlang.«=:=/2» x y = .ok (.atom "false") ↔ Term.compareExact (Term.fuel x y) x y ≠ .eq := by
  simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide]
  split <;> simp_all [Term.true, Term.false]

theorem exact_symm {x y : Term} (h : Term.compareExact (Term.fuel x y) x y = .eq) :
    Term.compareExact (Term.fuel y x) y x = .eq := by
  rw [Term.compareExact_swap, h]; rfl

theorem exact_trans {x y z : Term} (h1 : Term.compareExact (Term.fuel x y) x y = .eq)
    (h2 : Term.compareExact (Term.fuel y z) y z = .eq) :
    Term.compareExact (Term.fuel x z) x z = .eq := by
  rw [Term.compareExact_congr_left h1]; exact h2

/-! The names a pattern binds. -/

theorem member_cons (q o rest : Term) :
    «member?/2» q (.cons o rest) =
      Lynx.Except.orElse (Erlang.erlang.«=:=/2» q o) («member?/2» q rest) := by
  rw [«member?/2».eq_def]

@[simp] theorem member_nil (q : Term) : «member?/2» q .nil = .ok (.atom "false") := by
  rw [«member?/2».eq_def]; simp [pure, Except.pure]

theorem member_cons_true (q o rest : Term) :
    «member?/2» q (.cons o rest) = .ok (.atom "true") ↔
      Term.compareExact (Term.fuel q o) q o = .eq ∨ «member?/2» q rest = .ok (.atom "true") := by
  rw [member_cons, Lynx.Except.orElse_eq_true, exact_true_iff, exact_false_iff]
  by_cases h : Term.compareExact (Term.fuel q o) q o = .eq <;> simp [h]

/-- A member's bool. -/
theorem member_false {q l : Term} (h : «member?/2» q l ≠ .ok (.atom "true")) :
    «member?/2» q l = .ok (.atom "false") := by
  rcases Lowering.member_bool' q l with e | e
  · exact absurd e h
  · exact e

theorem member_congr {q v : Term} (h : Term.compareExact (Term.fuel q v) q v = .eq) (l : Term) :
    «member?/2» q l = «member?/2» v l := by
  induction l using «member?/2».induct with
  | case1 o rest ih =>
    rw [member_cons, member_cons, ih]
    congr 1
    by_cases hv : Term.compareExact (Term.fuel v o) v o = .eq
    · rw [(exact_true_iff v o).mpr hv, (exact_true_iff q o).mpr (exact_trans h hv)]
    · have hq : Term.compareExact (Term.fuel q o) q o ≠ .eq := fun e =>
        hv (exact_trans (exact_symm h) e)
      rw [(exact_false_iff v o).mpr hv, (exact_false_iff q o).mpr hq]
  | case2 l n1 =>
    rw [«member?/2».eq_def, «member?/2».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · rfl

/-- The names of a pattern given others: the pattern's own and those. -/
theorem names_acc_aux (p acc0 : Term) : ∀ acc l l0, «names/2» p acc = .ok l →
    «names/2» p .nil = .ok l0 →
    ∀ q, «member?/2» q l = .ok (.atom "true") ↔
      «member?/2» q l0 = .ok (.atom "true") ∨ «member?/2» q acc = .ok (.atom "true") := by
  induction p, acc0 using «names/2».induct with
  | case1 acc0 v =>
    intro acc l l0 hl hl0 q
    rw [«names/2».eq_def] at hl hl0
    simp [pure, Except.pure] at hl hl0
    subst hl hl0
    simp [member_cons_true]
  | case2 acc0 ph pt ih2 ih1 =>
    intro acc l l0 hl hl0 q
    have ih1 := ih1 .nil
    rw [«names/2».eq_def] at hl hl0
    obtain ⟨lt, hlt⟩ := Lowering.names_returns pt acc
    obtain ⟨lt0, hlt0⟩ := Lowering.names_returns pt .nil
    obtain ⟨lh0, hlh0⟩ := Lowering.names_returns ph .nil
    simp only [hlt, hlt0, bind, Except.bind] at hl hl0
    rw [ih1 lt l lh0 hl hlh0 q, ih1 lt0 l0 lh0 hl0 hlh0 q, ih2 acc lt lt0 hlt hlt0 q]
    simp only [or_assoc]
  | case3 acc0 pl ih =>
    intro acc l l0 hl hl0 q
    rw [«names/2».eq_def] at hl hl0
    exact ih acc l l0 hl hl0 q
  | case4 acc0 p n1 n2 n3 =>
    intro acc l l0 hl hl0 q
    rw [«names/2».eq_def] at hl hl0
    split at hl
    · exact (n1 _ rfl).elim
    · exact (n2 _ _ rfl).elim
    · exact (n3 _ rfl).elim
    · split at hl0
      · exact (n1 _ rfl).elim
      · exact (n2 _ _ rfl).elim
      · exact (n3 _ rfl).elim
      · simp [pure, Except.pure] at hl hl0
        subst hl hl0
        simp

theorem names_acc (p acc : Term) : ∀ l l0, «names/2» p acc = .ok l → «names/2» p .nil = .ok l0 →
    ∀ q, «member?/2» q l = .ok (.atom "true") ↔
      «member?/2» q l0 = .ok (.atom "true") ∨ «member?/2» q acc = .ok (.atom "true") :=
  names_acc_aux p .nil acc

/-- `q` is one of the names `p` binds. -/
abbrev Bound (q p : Term) : Prop :=
  ∃ l0, «names/2» p .nil = .ok l0 ∧ «member?/2» q l0 = .ok (.atom "true")

theorem distinct_cons {o rest : Term} (h : «distinct?/1» (.cons o rest) = .ok (.atom "true")) :
    «member?/2» o rest = .ok (.atom "false") ∧ «distinct?/1» rest = .ok (.atom "true") := by
  rw [«distinct?/1».eq_def] at h
  rcases Lowering.member_bool' o rest with e | e <;>
    simp_all [bind, Except.bind, Erlang.erlang.«not/1», Term.true, Term.false]

/-- The names before a pattern's are distinct and apart from its own. -/
theorem distinct_acc (p acc : Term) : ∀ l, «names/2» p acc = .ok l →
    «distinct?/1» l = .ok (.atom "true") →
    «distinct?/1» acc = .ok (.atom "true") ∧
      ∀ q, Bound q p → «member?/2» q acc = .ok (.atom "false") := by
  induction p, acc using «names/2».induct with
  | case1 acc v =>
    intro l hl hd
    rw [«names/2».eq_def] at hl
    simp [pure, Except.pure] at hl
    subst hl
    obtain ⟨hm, hd'⟩ := distinct_cons hd
    refine ⟨hd', fun q ⟨l0, hl0, hq⟩ => ?_⟩
    rw [«names/2».eq_def] at hl0
    simp [pure, Except.pure] at hl0
    subst hl0
    rw [member_cons_true] at hq
    rcases hq with hq | hq
    · rw [member_congr hq]; exact hm
    · simp at hq
  | case2 acc ph pt ih2 ih1 =>
    intro l hl hd
    rw [«names/2».eq_def] at hl
    obtain ⟨lt, hlt⟩ := Lowering.names_returns pt acc
    simp only [hlt, bind, Except.bind] at hl
    obtain ⟨hdt, hph⟩ := ih1 lt l hl hd
    obtain ⟨hda, hpt⟩ := ih2 lt hlt hdt
    refine ⟨hda, fun q ⟨l0, hl0, hq⟩ => ?_⟩
    rw [«names/2».eq_def] at hl0
    obtain ⟨lt0, hlt0⟩ := Lowering.names_returns pt .nil
    obtain ⟨lh0, hlh0⟩ := Lowering.names_returns ph .nil
    simp only [hlt0, bind, Except.bind] at hl0
    rcases (names_acc ph lt0 l0 lh0 hl0 hlh0 q).mp hq with h | h
    · have hn := hph q ⟨lh0, hlh0, h⟩
      apply member_false
      intro ha
      have := (names_acc pt acc lt lt0 hlt hlt0 q).mpr (.inr ha)
      simp_all
    · exact hpt q ⟨lt0, hlt0, h⟩
  | case3 acc pl ih =>
    intro l hl hd
    rw [«names/2».eq_def] at hl
    obtain ⟨hda, hq⟩ := ih l hl hd
    refine ⟨hda, fun q ⟨l0, hl0, h⟩ => hq q ⟨l0, by rw [«names/2».eq_def] at hl0; exact hl0, h⟩⟩
  | case4 acc p n1 n2 n3 =>
    intro l hl hd
    have e : ∀ a, «names/2» p a = .ok a := by
      intro a
      rw [«names/2».eq_def]
      split
      · exact (n1 _ rfl).elim
      · exact (n2 _ _ rfl).elim
      · exact (n3 _ rfl).elim
      · rfl
    rw [e] at hl
    simp at hl
    subst hl
    refine ⟨hd, fun q ⟨l0, hl0, h⟩ => ?_⟩
    rw [e] at hl0
    simp at hl0
    subst hl0
    simp at h

/-! What a clause's match leaves in the environment. -/

/-- A match fails, or binds each name the pattern binds and leaves the
rest of the environment as it was. -/
theorem match_keeps (p x env : Term) : ∀ e, env = .map e →
    «match/3» p x env = .ok (.atom "error") ∨
      ∃ e1, «match/3» p x env = .ok (.tuple ⟨[.atom "ok", .map e1]⟩) ∧
        ∀ q, ¬ Bound q p → Term.mapLookup e1 q = Term.mapLookup e q := by
  induction p, x, env using «match/3».induct with
  | case1 env name value =>
    intro e he
    subst he
    right
    refine ⟨Term.mapPut name value e, by rw [«match/3».eq_def]; simp [bind, Except.bind, pure, Except.pure], ?_⟩
    intro q hq
    rw [Term.mapLookup_mapPut]
    split
    · rename_i hc
      exact absurd ⟨_, by rw [«names/2».eq_def]; rfl, by simp [member_cons_true, hc]⟩ hq
    · rfl
  | case2 env value =>
    intro e he
    subst he
    right
    exact ⟨e, by rw [«match/3».eq_def]; rfl, fun _ _ => rfl⟩
  | case3 env lit value =>
    intro e he
    subst he
    rw [«match/3».eq_def]
    rcases exact_bool value lit with h | h
    · right; exact ⟨e, by simp [h, bind, Except.bind, pure, Except.pure, Term.true], fun _ _ => rfl⟩
    · left; simp [h, bind, Except.bind, pure, Except.pure, Term.false]
  | case4 env ph pt h t ih1 ih2 =>
    intro e he
    subst he
    rw [«match/3».eq_def]
    try dsimp only
    rcases ih1 e rfl with h1 | ⟨e2, h1, k1⟩
    · left; simp [h1, bind, Except.bind, pure, Except.pure]
    · simp only [h1, bind, Except.bind]
      rcases ih2 (.map e2) e2 rfl with h2 | ⟨e1, h2, k2⟩
      · left; exact h2
      · right
        refine ⟨e1, h2, fun q hq => ?_⟩
        obtain ⟨lt0, hlt0⟩ := Lowering.names_returns pt .nil
        obtain ⟨lh0, hlh0⟩ := Lowering.names_returns ph .nil
        obtain ⟨l0, hl0⟩ := Lowering.names_returns ph lt0
        have hpc : «names/2» (.tuple ⟨[.atom "pcons", ph, pt]⟩) .nil = .ok l0 := by
          rw [«names/2».eq_def]; simp [hlt0, hl0, bind, Except.bind]
        have nt : ¬ Bound q pt := fun ⟨l', hl', hm⟩ => by
          obtain rfl : lt0 = l' := Except.ok.inj (hlt0.symm.trans hl')
          exact hq ⟨l0, hpc, (names_acc ph lt0 l0 lh0 hl0 hlh0 q).mpr (.inr hm)⟩
        have nh : ¬ Bound q ph := fun ⟨l', hl', hm⟩ => by
          obtain rfl : lh0 = l' := Except.ok.inj (hlh0.symm.trans hl')
          exact hq ⟨l0, hpc, (names_acc ph lt0 l0 lh0 hl0 hlh0 q).mpr (.inl hm)⟩
        rw [k2 q nt, k1 q nh]
  | case5 env plist value ih =>
    intro e he
    subst he
    rw [«match/3».eq_def]
    try dsimp only
    cases value with
    | tuple es =>
      simp only [Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_to_list/1», bind, Except.bind,
        Term.true]
      rcases ih _ e rfl with h | ⟨e1, h, k⟩
      · left; simpa using h
      · right
        refine ⟨e1, by simpa using h, fun q hq => k q fun ⟨l0, hl0, hm⟩ => hq ⟨l0, ?_, hm⟩⟩
        rw [«names/2».eq_def]; exact hl0
    | _ => left; simp [Erlang.erlang.«is_tuple/1», bind, Except.bind, pure, Except.pure, Term.false]
  | case6 env p v n1 n2 n3 n4 n5 =>
    intro e he
    left
    rw [«match/3».eq_def]
    split
    all_goals first
      | rfl
      | (exfalso; excluded n1) | (exfalso; excluded n2) | (exfalso; excluded n3)
      | (exfalso; excluded n4) | (exfalso; excluded n5)

/-! A clause body that builds back what its pattern matched gives the
subject. -/

theorem proper_list (L : List Term) : «proper?/1» (Term.list L) = .ok (.atom "true") := by
  induction L with
  | nil => rw [«proper?/1».eq_def]; simp [Term.list, pure, Except.pure]
  | cons h t ih => rw [«proper?/1».eq_def]; simpa [Term.list] using ih

theorem elements_int (pl : Term) : ∃ k : Int, 0 ≤ k ∧ «elements/1» pl = .ok (.integer k) := by
  induction pl using «elements/1».induct with
  | case1 h t ih =>
    obtain ⟨k, hk, e⟩ := ih
    refine ⟨1 + k, by omega, ?_⟩
    rw [«elements/1».eq_def]
    simp [e, bind, Except.bind]
  | case2 => exact ⟨0, by omega, by rw [«elements/1».eq_def]; rfl⟩
  | case3 pl n1 n2 =>
    refine ⟨256, by omega, ?_⟩
    rw [«elements/1».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · exact (n2 rfl).elim
    · rfl

/-- A list pattern of few elements matches only a list of as many. -/
theorem short_length (L : List Term) : ∀ pl (k : Int) env b, «elements/1» pl = .ok (.integer k) →
    k ≤ 255 → «match/3» pl (Term.list L) env = .ok (.tuple ⟨[.atom "ok", b]⟩) →
    (L.length : Int) ≤ k := by
  induction L with
  | nil =>
    intro pl k env b he _ _
    obtain ⟨k', hk', e⟩ := elements_int pl
    rw [e] at he; simp at he; subst he
    simpa using hk'
  | cons a L' ih =>
    intro pl k env b he hk hm
    rw [«elements/1».eq_def] at he
    split at he
    · rename_i h t
      obtain ⟨k', hk', e⟩ := elements_int t
      simp [e, bind, Except.bind] at he
      subst he
      rw [«match/3».eq_def] at hm
      simp only [Term.list] at hm
      try dsimp only at hm
      cases h1 : «match/3» h a env with
      | error e => simp [h1, bind, Except.bind] at hm
      | ok r =>
        simp only [h1, bind, Except.bind] at hm
        split at hm
        · have := ih t k' _ b e (by omega) hm
          simp; omega
        · simp [pure, Except.pure] at hm
        · simp at hm
    · rw [«match/3».eq_def] at hm
      simp [Term.list, bind, Except.bind, Erlang.erlang.«=:=/2», pure, Except.pure] at hm
    · simp [pure, Except.pure] at he
      omega

theorem plain_bool (l : Term) : IsBool («plain?/1» l) := by
  unfold «plain?/1»
  cases l <;> simp [IsBool, Erlang.erlang.«is_atom/1», Erlang.erlang.«is_integer/1»,
    Erlang.erlang.«=:=/2», Term.true, Term.false]
  all_goals (split <;> simp)

theorem rebuilds_bool (p t : Term) : IsBool («rebuilds?/2» p t) := by
  induction p, t using «rebuilds?/2».induct with
  | case1 v w => rw [«rebuilds?/2».eq_def]; exact exact_bool v w
  | case2 l m => rw [«rebuilds?/2».eq_def]; exact andAlso_bool (plain_bool l) (exact_bool l m)
  | case3 ph pt h t ih1 ih2 => rw [«rebuilds?/2».eq_def]; exact andAlso_bool ih1 ih2
  | case4 pl l ih =>
    rw [«rebuilds?/2».eq_def]
    obtain ⟨k, -, e⟩ := elements_int pl
    simp only [e, bind, Except.bind, Erlang.erlang.«=</2_integers»]
    refine andAlso_bool ?_ ih
    split <;> simp [IsBool, Term.true, Term.false]
  | case5 p t n1 n2 n3 n4 =>
    rw [«rebuilds?/2».eq_def]
    split
    all_goals first
      | exact (n1 _ _ rfl rfl).elim | exact (n2 _ _ rfl rfl).elim
      | exact (n3 _ _ _ _ rfl rfl).elim | exact (n4 _ _ rfl rfl).elim
      | simp [IsBool, pure, Except.pure, Term.false]

theorem distinct_bool (l : Term) : IsBool («distinct?/1» l) := by
  induction l using «distinct?/1».induct with
  | case1 o rest ih =>
    rw [«distinct?/1».eq_def]
    rcases Lowering.member_bool' o rest with h | h <;>
      simp [h, bind, Except.bind, Erlang.erlang.«not/1», IsBool, Term.true, Term.false]
    exact ih
  | case2 l n1 =>
    rw [«distinct?/1».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · simp [IsBool, pure, Except.pure]

/-- What `rebuilds?/2` accepts evaluates, where the pattern's names have
what the match bound them to, to what the pattern matched. -/
theorem rebuild (p t : Term) : «rebuilds?/2» p t = .ok (.atom "true") →
    ∀ acc l, «names/2» p acc = .ok l → «distinct?/1» l = .ok (.atom "true") →
    ∀ x e e1, «match/3» p x (.map e) = .ok (.tuple ⟨[.atom "ok", .map e1]⟩) →
    ∀ e', (∀ q, Bound q p → Term.mapLookup e' q = Term.mapLookup e1 q) →
    ∀ st, «eval/3» t (.map e') st = .ok (R x st) := by
  induction p, t using «rebuilds?/2».induct with
  | case1 v w =>
    intro hr acc l hl hd x e e1 hm e' agree st
    rw [«rebuilds?/2».eq_def] at hr
    have hvw := (exact_true_iff v w).mp hr
    rw [«match/3».eq_def] at hm
    simp [bind, Except.bind, pure, Except.pure] at hm
    subst hm
    have hb : Bound w (.tuple ⟨[.atom "pvar", v]⟩) :=
      ⟨_, by rw [«names/2».eq_def]; rfl, by simp [member_cons_true, exact_symm hvw]⟩
    rw [eval_var, map_get, agree w hb, Term.mapLookup_mapPut]
    simp [exact_symm hvw, pure, Except.pure]
  | case2 l m =>
    intro hr acc l' hl hd x e e1 hm e' agree st
    rw [«rebuilds?/2».eq_def] at hr
    simp only [Lynx.Except.andAlso_eq_true] at hr
    obtain ⟨hp, hlm⟩ := hr
    rw [«match/3».eq_def] at hm
    rcases exact_bool x l with h | h
    · simp only [h, bind, Except.bind, pure, Except.pure, Term.true] at hm
      have hxl := (exact_true_iff x l).mp h
      have hlm := (exact_true_iff l m).mp hlm
      unfold «plain?/1» at hp
      have same : x = l ∧ m = l := by
        cases l <;> simp [Erlang.erlang.«is_atom/1», Erlang.erlang.«is_integer/1»,
          Erlang.erlang.«=:=/2», Term.true, Term.false] at hp
        all_goals first
          | (exact ⟨by simpa using hxl, by simpa using exact_symm hlm⟩)
          | (split at hp <;> simp_all)
      obtain ⟨rfl, rfl⟩ := same
      simp
    · simp [h, bind, Except.bind, pure, Except.pure, Term.false] at hm
  | case3 ph pt h t ih1 ih2 =>
    intro hr acc l hl hd x e e1 hm e' agree st
    rw [«rebuilds?/2».eq_def] at hr
    simp only [Lynx.Except.andAlso_eq_true] at hr
    obtain ⟨hr1, hr2⟩ := hr
    rw [«names/2».eq_def] at hl
    obtain ⟨lt, hlt⟩ := Lowering.names_returns pt acc
    simp only [hlt, bind, Except.bind] at hl
    obtain ⟨hdt, hph⟩ := distinct_acc ph lt l hl hd
    cases x with
    | cons xh xt =>
      rw [«match/3».eq_def] at hm
      try dsimp only at hm
      rcases match_keeps ph xh (.map e) e rfl with h1 | ⟨e2, h1, k1⟩
      · simp [h1, bind, Except.bind, pure, Except.pure] at hm
      · simp only [h1, bind, Except.bind] at hm
        obtain ⟨lt0, hlt0⟩ := Lowering.names_returns pt .nil
        obtain ⟨lh0, hlh0⟩ := Lowering.names_returns ph .nil
        obtain ⟨l0, hl0⟩ := Lowering.names_returns ph lt0
        have hpc : «names/2» (.tuple ⟨[.atom "pcons", ph, pt]⟩) .nil = .ok l0 := by
          rw [«names/2».eq_def]; simp [hlt0, hl0, bind, Except.bind]
        have bh : ∀ q, Bound q ph → Bound q (.tuple ⟨[.atom "pcons", ph, pt]⟩) :=
          fun q ⟨l', hl', hm'⟩ => by
            obtain rfl : lh0 = l' := Except.ok.inj (hlh0.symm.trans hl')
            exact ⟨l0, hpc, (names_acc ph lt0 l0 lh0 hl0 hlh0 q).mpr (.inl hm')⟩
        have bt : ∀ q, Bound q pt → Bound q (.tuple ⟨[.atom "pcons", ph, pt]⟩) :=
          fun q ⟨l', hl', hm'⟩ => by
            obtain rfl : lt0 = l' := Except.ok.inj (hlt0.symm.trans hl')
            exact ⟨l0, hpc, (names_acc ph lt0 l0 lh0 hl0 hlh0 q).mpr (.inr hm')⟩
        rcases match_keeps pt xt (.map e2) e2 rfl with h2 | ⟨e3, h2, k2⟩
        · rw [h2] at hm; simp at hm
        · rw [h2] at hm
          simp at hm
          subst hm
          have nt : ∀ q, Bound q ph → ¬ Bound q pt := fun q hb ⟨l', hl', hm'⟩ => by
            obtain rfl : lt0 = l' := Except.ok.inj (hlt0.symm.trans hl')
            have hn := hph q hb
            have := (names_acc pt acc lt lt0 hlt hlt0 q).mpr (.inl hm')
            simp_all
          have eh := ih1 hr1 lt l hl hd xh e e2 h1 e'
            (fun q hb => (agree q (bh q hb)).trans (k2 q (nt q hb))) st
          have et := ih2 hr2 acc lt hlt hdt xt e2 _ h2 e' (fun q hb => agree q (bt q hb)) st
          rw [eval_cons, eh, andThen_R, et, andThen_R]
    | _ =>
      rw [«match/3».eq_def] at hm
      simp at hm
  | case4 pl l ih =>
    intro hr acc l' hl hd x e e1 hm e' agree st
    rw [«rebuilds?/2».eq_def] at hr
    obtain ⟨k, -, ek⟩ := elements_int pl
    simp only [ek, bind, Except.bind, Erlang.erlang.«=</2_integers», Lynx.Except.andAlso_eq_true] at hr
    obtain ⟨hs, hr⟩ := hr
    have hk : k ≤ 255 := by split at hs <;> simp_all [Term.true, Term.false]
    rw [«names/2».eq_def] at hl
    cases x with
    | tuple es =>
      rw [«match/3».eq_def] at hm
      simp only [Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_to_list/1», bind, Except.bind,
        Term.true] at hm
      try dsimp only at hm
      have hlen := short_length es.toList pl k _ _ ek hk hm
      have el := ih hr acc l' hl hd _ e e1 hm e' (fun q ⟨l0, hl0, hq⟩ => agree q
        ⟨l0, by rw [«names/2».eq_def]; exact hl0, hq⟩) st
      rw [eval_tuple, el, andThen_R]
      unfold «tupled/1»
      simp only [proper_list, bind, Except.bind, Erlang.erlang.«list_to_tuple/1»,
        Term.properList?_list]
      have : es.toList.toArray.size < 2 ^ 24 := by simp at hlen ⊢; omega
      simp [this, pure, Except.pure]
    | _ =>
      rw [«match/3».eq_def] at hm
      simp [Erlang.erlang.«is_tuple/1», bind, Except.bind, pure, Except.pure, Term.false] at hm
  | case5 p t n1 n2 n3 n4 =>
    intro hr
    exfalso
    rw [«rebuilds?/2».eq_def] at hr
    split at hr
    all_goals first
      | exact n1 _ _ rfl rfl | exact n2 _ _ rfl rfl | exact n3 _ _ _ _ rfl rfl
      | exact n4 _ _ rfl rfl | simp [pure, Except.pure] at hr

/-- A name bound to the subject and read straight back is the subject:
`case s do x -> x end` gives `s`. -/
theorem match_var_spec (s : Term) (hc : Term.Canonical s) : Spec s («match_var/1» s) := by
  unfold «match_var/1»
  split
  · rename_i v w e
    rcases exact_bool v w with h | h
    · right
      have hvw := (exact_true_iff v w).mp h
      refine ⟨.tuple #[.atom "subject"], by simp [h, bind, Except.bind, pure, Except.pure, Term.true],
        by simp, fun env hm st => ?_⟩
      obtain ⟨en, rfl⟩ := map_env hm
      rw [eval_match, eval_subject, map_get]
      simp [bind, Except.bind, pure, Except.pure, eval_var, map_get, Term.mapLookup_mapPut,
        exact_symm hvw]
    · left; simp [h, bind, Except.bind, pure, Except.pure, Term.false]
  · left; rfl

/-- A `case` whose clauses give back the subject is the subject. -/
theorem case_subject_spec (s : Term) (hc : Term.Canonical s) : Spec s («case_subject/1» s) := by
  unfold «case_subject/1»
  split
  · rename_i x
    refine .inr ⟨x, rfl, by simp_all, fun env hm st => ?_⟩
    obtain ⟨en, rfl⟩ := map_env hm
    rw [eval_case]
    apply andThen_self
    intro v s1 _
    simp [bind, Except.bind, eval_subject, map_get, pure, Except.pure]
  · left; rfl

/-- The subject is the same in a clause whose pattern binds no name for
it. -/
theorem free_zero {p l : Term} (hl : «names/2» p .nil = .ok l)
    (hm : «member?/2» (.integer 0) l = .ok (.atom "false")) : ¬ Bound (.integer 0) p :=
  fun ⟨l', hl', hm'⟩ => by
    obtain rfl : l = l' := Except.ok.inj (hl.symm.trans hl'); simp_all

/-- A clause that gives back the subject, before clauses that give it
back, gives it back whether it matches or not. -/
theorem match_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («match_same/1» s) := by
  unfold «match_same/1»
  split
  · rename_i p
    obtain ⟨l, hl⟩ := Lowering.names_returns p .nil
    rcases Lowering.member_bool' (.integer 0) l with h | h
    · left; simp [hl, h, bind, Except.bind, pure, Except.pure]
    · right
      refine ⟨.tuple #[.atom "subject"], by simp [hl, h, bind, Except.bind, pure, Except.pure],
        by simp, fun env hm st => ?_⟩
      obtain ⟨en, rfl⟩ := map_env hm
      rw [eval_match, map_get]
      simp only [bind, Except.bind]
      rcases match_keeps p ((Term.mapLookup en (.integer 0)).getD (.atom "nil")) (.map en) en rfl with hk | ⟨e1, hk, k⟩
      · rw [hk]; rfl
      · rw [hk]
        dsimp only
        simp [eval_subject, map_get, k _ (free_zero hl h), bind, Except.bind, pure, Except.pure]
  · left; rfl

/-- A clause whose body builds back what its pattern matched gives back
the subject instead. -/
theorem match_self_spec (s : Term) (hc : Term.Canonical s) : Spec s («match_self/1» s) := by
  unfold «match_self/1»
  split
  · rename_i p t e
    obtain ⟨l, hl⟩ := Lowering.names_returns p .nil
    simp only [hl, bind, Except.bind]
    rcases rebuilds_bool p t with hr | hr
    rotate_left
    · left; simp [hr, pure, Except.pure]
    rcases distinct_bool l with hd | hd
    rotate_left
    · left; simp [hr, hd, pure, Except.pure]
    rcases Lowering.member_bool' (.integer 0) l with h0 | h0
    · left; simp [hr, hd, h0, Erlang.erlang.«not/1», bind, Except.bind, pure, Except.pure]
    · right
      refine ⟨.tuple #[.atom "match", p, .tuple #[.atom "subject"], e],
        by simp [hr, hd, h0, Erlang.erlang.«not/1», bind, Except.bind, pure, Except.pure], by simp_all,
        fun env hm st => ?_⟩
      obtain ⟨en, rfl⟩ := map_env hm
      rw [eval_match, eval_match, map_get]
      simp only [bind, Except.bind]
      rcases match_keeps p ((Term.mapLookup en (.integer 0)).getD (.atom "nil")) (.map en) en rfl with hk | ⟨e1, hk, k⟩
      · rw [hk]; rfl
      · rw [hk]
        show «eval/3» t (.map e1) st = «eval/3» (.tuple #[.atom "subject"]) (.map e1) st
        rw [rebuild p t hr .nil l hl hd _ en e1 hk e1 (fun _ _ => rfl) st]
        simp [eval_subject, map_get, k _ (free_zero hl h0), bind, Except.bind, pure, Except.pure]
  · left; rfl

/-- What the integer arithmetic of the core gives. -/
local macro "arith" : tactic => `(tactic|
  simp [«attempt/3», «apply_op/3», Erlang.erlang.«==/2», Erlang.erlang.«/=/2», bind, Except.bind,
    pure, Except.pure, Lynx.Except.tryWith_ok])

/-- `x o u → x`, for an integer `x` and a unit `u` of `o`. -/
theorem eval_unit (o : Term) (u : Int) (x env st : Term) (hi : «integer?/1» x = .ok Term.true)
    (hu : ∀ n, «apply_op/3» o (.integer n) (.integer u) = .ok (.integer n)) :
    «eval/3» (.tuple #[.atom "op", o, x, .tuple #[.atom "lit", .integer u]]) env st =
      «eval/3» x env st := by
  rw [eval_op]
  apply andThen_self
  intro v s1 he
  obtain ⟨n, rfl⟩ := integer_spec x hi env st _ _ he
  simp only [eval_lit, andThen_R]
  exact op_result (hu n)

/-- Canonical terms that are `=:=` are equal. -/
theorem same_of_exact {x y : Term} (hx : Term.Canonical x) (hy : Term.Canonical y)
    (h : Erlang.erlang.«=:=/2» x y = .ok Term.true) : x = y := by
  simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide] at h
  split at h
  · next hy' => exact Term.eq_of_canonical hx hy (of_decide_eq_true hy')
  · simp [Term.false] at h

/-- x + 0 → x -/
theorem add_zero_spec (s : Term) (hc : Term.Canonical s) : Spec s («add_zero/1» s) := by
  unfold «add_zero/1»
  split
  · rename_i x
    rcases integer_bool x with hi | hi
    · right
      exact ⟨x, by simp [hi, pure, Except.pure, Term.true], by simp_all,
        fun env _ st => eval_add_zero x env st hi⟩
    · left; simp [hi, pure, Except.pure, Term.false]
  · left; rfl

/-- x * 0 → 0 -/
theorem mul_zero_spec (s : Term) (hc : Term.Canonical s) : Spec s («mul_zero/1» s) := by
  unfold «mul_zero/1»
  split
  · rename_i x
    rcases andAlso_bool (bb := true) (integer_bool x) (total_bool x) with h | h
    · right
      obtain ⟨hi, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      refine ⟨.tuple #[.atom "lit", .integer 0],
        by simp [h, pure, Except.pure, Term.true], by simp, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec x ht env hm st
      obtain ⟨n, rfl⟩ := integer_spec x hi env st _ _ hv
      simp only [eval_op, hv, andThen_R, eval_lit]
      arith
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- a + b → b + a -/
theorem add_comm_spec (s : Term) (hc : Term.Canonical s) : Spec s («add_comm/1» s) := by
  unfold «add_comm/1»
  split
  · rename_i a b
    rcases andAlso_bool (bb := true) (andAlso_bool (bb := true)
        (andAlso_bool (bb := true) (integer_bool a) (integer_bool b)) (total_bool a))
        (total_bool b) with h | h
    · right
      obtain ⟨⟨⟨hia, hib⟩, hta⟩, htb⟩ := by simpa using h
      refine ⟨.tuple #[.atom "op", .atom "add", b, a],
        by simp [h, pure, Except.pure, Term.true], by simp_all, fun env hm st => ?_⟩
      obtain ⟨va, ea⟩ := total_spec a hta env hm st
      obtain ⟨vb, eb⟩ := total_spec b htb env hm st
      obtain ⟨m, rfl⟩ := integer_spec a hia env st _ _ ea
      obtain ⟨n, rfl⟩ := integer_spec b hib env st _ _ eb
      simp only [eval_op, ea, eb, andThen_R]
      simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure,
        Lynx.Except.tryWith_ok, Int.add_comm]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- if c, do: t, else: t → t -/
theorem if_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_same/1» s) := by
  unfold «if_same/1»
  split
  · rename_i c t e
    rcases andAlso_bool (bb := false) (exact_bool t e) (total_bool c) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have hct : Term.Canonical t := by simp_all
      have same : t = e := same_of_exact hct (by simp_all) hx
      subst same
      refine ⟨t, by simp [ht, pure, Except.pure, Term.true], hct, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec c ht env hm st
      simp [eval_if, hv]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- m + n → their sum, for integer literals -/
theorem fold_add_spec (s : Term) (hc : Term.Canonical s) : Spec s («fold_add/1» s) := by
  unfold «fold_add/1»
  split
  · rename_i m n
    rcases andAlso_bool (bb := false) (is_integer_bool m) (is_integer_bool n) with h | h
    · right
      obtain ⟨hm, hn⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      obtain ⟨i, rfl⟩ := int_of m hm
      obtain ⟨j, rfl⟩ := int_of n hn
      refine ⟨.tuple #[.atom "lit", .integer (i + j)],
        by simp [pure, Except.pure, Term.true], by simp, fun env _ st => ?_⟩
      simp only [eval_op, eval_lit, andThen_R]
      arith
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- x * 1 → x -/
theorem mul_one_spec (s : Term) (hc : Term.Canonical s) : Spec s («mul_one/1» s) := by
  unfold «mul_one/1»
  split
  · rename_i x
    rcases integer_bool x with hi | hi
    · right
      exact ⟨x, by simp [hi, pure, Except.pure, Term.true], by simp_all,
        fun env _ st => eval_unit _ 1 x env st hi fun n => by simp [«apply_op/3»]⟩
    · left; simp [hi, pure, Except.pure, Term.false]
  · left; rfl

/-- x - 0 → x -/
theorem sub_zero_spec (s : Term) (hc : Term.Canonical s) : Spec s («sub_zero/1» s) := by
  unfold «sub_zero/1»
  split
  · rename_i x
    rcases integer_bool x with hi | hi
    · right
      exact ⟨x, by simp [hi, pure, Except.pure, Term.true], by simp_all,
        fun env _ st => eval_unit _ 0 x env st hi fun n => by simp [«apply_op/3»]⟩
    · left; simp [hi, pure, Except.pure, Term.false]
  · left; rfl

/-- x - x → 0 -/
theorem sub_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («sub_same/1» s) := by
  unfold «sub_same/1»
  split
  · rename_i x y
    rcases andAlso_bool (bb := true) (andAlso_bool (bb := false) (exact_bool x y) (integer_bool x))
        (total_bool x) with h | h
    · right
      obtain ⟨⟨hx, hi⟩, ht⟩ := by simpa using h
      have same : x = y := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨.tuple #[.atom "lit", .integer 0],
        by simp [hi, ht, Lynx.Except.andAlso_eq, bind, Except.bind, pure, Except.pure, Term.true],
        by simp, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec x ht env hm st
      obtain ⟨n, rfl⟩ := integer_spec x hi env st _ _ hv
      simp only [eval_op, hv, andThen_R, eval_lit]
      arith
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- x == x → true -/
theorem eq_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («eq_same/1» s) := by
  unfold «eq_same/1»
  split
  · rename_i x y
    rcases andAlso_bool (bb := false) (exact_bool x y) (total_bool x) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : x = y := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨.tuple #[.atom "lit", .atom "true"],
        by simp [ht, bind, Except.bind, pure, Except.pure, Term.true], by simp, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec x ht env hm st
      simp only [eval_op, hv, andThen_R, eval_lit]
      arith
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- if !c, do: t, else: e → if c, do: e, else: t -/
theorem if_not_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_not/1» s) := by
  unfold «if_not/1»
  split
  · rename_i c t e
    refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    rw [eval_if, eval_if, eval_not, andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- if with a literal condition -/
theorem if_lit_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_lit/1» s) := by
  unfold «if_lit/1»
  split
  · rename_i v t e
    right
    refine ⟨if truthy v then t else e, ?_, by split <;> simp_all, fun env _ st => ?_⟩
    · pick_truthy
    · rw [eval_if]
      cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- if c, do: false, else: true → !c -/
theorem if_negate_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_negate/1» s) := by
  unfold «if_negate/1»
  split
  · rename_i c
    refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    rw [eval_if, eval_not]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- && with a literal first operand -/
theorem and_lit_spec (s : Term) (hc : Term.Canonical s) : Spec s («and_lit/1» s) := by
  unfold «and_lit/1»
  split
  · rename_i v b
    right
    refine ⟨if truthy v then b else .tuple ⟨[.atom "lit", v]⟩, ?_, by split <;> simp_all,
      fun env _ st => ?_⟩
    · pick_truthy
    · rw [eval_and]
      cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- || with a literal first operand -/
theorem or_lit_spec (s : Term) (hc : Term.Canonical s) : Spec s («or_lit/1» s) := by
  unfold «or_lit/1»
  split
  · rename_i v b
    right
    refine ⟨if truthy v then .tuple ⟨[.atom "lit", v]⟩ else b, ?_, by split <;> simp_all,
      fun env _ st => ?_⟩
    · pick_truthy
    · rw [eval_or]
      cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- a && a → a, for a total `a`: evaluating it twice would repeat its calls. -/
theorem and_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («and_same/1» s) := by
  unfold «and_same/1»
  split
  · rename_i a b
    rcases andAlso_bool (bb := false) (exact_bool a b) (total_bool a) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : a = b := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨a, by simp [ht, pure, Except.pure, Term.true], by simp_all, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec a ht env hm st
      simp [eval_and, hv]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- a || a → a, for a total `a`. -/
theorem or_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («or_same/1» s) := by
  unfold «or_same/1»
  split
  · rename_i a b
    rcases andAlso_bool (bb := false) (exact_bool a b) (total_bool a) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : a = b := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨a, by simp [ht, pure, Except.pure, Term.true], by simp_all, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec a ht env hm st
      simp [eval_or, hv]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

set_option hygiene false in
/-- A rule on a `boolean?` operand, once it splits on the operand's value. -/
local macro "on_boolean" : tactic => `(tactic| (
  intro v s1 he
  rcases boolean_spec x hb env st v s1 he with rfl | rfl <;> simp <;> arith))

set_option hygiene false in
/-- A `boolean?` rule's shape: the rule matched, and its side condition
decides. -/
local macro "boolean_rule" r:term "," body:tacticSeq : tactic => `(tactic| (
  split
  · rename_i x
    rcases boolean_bool x with hb | hb
    · right
      refine ⟨$r, by simp [hb, pure, Except.pure, Term.true], by simp_all, fun env _ st => ?_⟩
      ($body:tacticSeq)
    · left; simp [hb, pure, Except.pure, Term.false]
  · left; rfl))

/-- !!x → x -/
theorem not_not_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_not/1» s) := by
  unfold «not_not/1»
  boolean_rule x,
    rw [eval_not, eval_not, andThen_assoc]
    apply andThen_self
    on_boolean

/-- x == true → x -/
theorem eq_true_spec (s : Term) (hc : Term.Canonical s) : Spec s («eq_true/1» s) := by
  unfold «eq_true/1»
  boolean_rule x,
    rw [eval_op]
    apply andThen_self
    on_boolean

/-- x == false → !x -/
theorem eq_false_spec (s : Term) (hc : Term.Canonical s) : Spec s («eq_false/1» s) := by
  unfold «eq_false/1»
  boolean_rule .tuple #[.atom "not", x],
    rw [eval_op, eval_not]
    apply andThen_congr
    on_boolean

/-- if x, do: true, else: false → x -/
theorem if_bool_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_bool/1» s) := by
  unfold «if_bool/1»
  boolean_rule x,
    rw [eval_if]
    apply andThen_self
    on_boolean

/-- x && true → x -/
theorem and_true_spec (s : Term) (hc : Term.Canonical s) : Spec s («and_true/1» s) := by
  unfold «and_true/1»
  boolean_rule x,
    rw [eval_and]
    apply andThen_self
    on_boolean

/-- x || false → x -/
theorem or_false_spec (s : Term) (hc : Term.Canonical s) : Spec s («or_false/1» s) := by
  unfold «or_false/1»
  boolean_rule x,
    rw [eval_or]
    apply andThen_self
    on_boolean

/-- if a, do: a, else: b → a || b, for a total `a`: the `if` evaluates it twice. -/
theorem if_or_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_or/1» s) := by
  unfold «if_or/1»
  split
  · rename_i a t b
    rcases andAlso_bool (bb := false) (exact_bool a t) (total_bool a) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : a = t := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨.tuple #[.atom "or", a, b], by simp [ht, pure, Except.pure, Term.true],
        by simp_all, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec a ht env hm st
      simp [eval_if, eval_or, hv]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- if a, do: b, else: a → a && b, for a total `a`. -/
theorem if_and_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_and/1» s) := by
  unfold «if_and/1»
  split
  · rename_i a b e
    rcases andAlso_bool (bb := false) (exact_bool a e) (total_bool a) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : a = e := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨.tuple #[.atom "and", a, b], by simp [ht, pure, Except.pure, Term.true],
        by simp_all, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec a ht env hm st
      simp [eval_if, eval_and, hv]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- A negated comparison is the other comparison: both evaluate `a`,
then `b`, and compare. -/
theorem eval_not_cmp (o o' : Term) (a b env st : Term)
    (h : ∀ x y, «apply_op/3» o' x y = .ok
      (if truthy (match «apply_op/3» o x y with | .ok v => v | .error _ => .atom "nil")
        then .atom "false" else .atom "true"))
    (ho : ∀ x y, ∃ v, «apply_op/3» o x y = .ok v) :
    «eval/3» (.tuple #[.atom "not", .tuple #[.atom "op", o, a, b]]) env st =
      «eval/3» (.tuple #[.atom "op", o', a, b]) env st := by
  rw [eval_not, eval_op, eval_op, andThen_assoc]
  apply andThen_congr
  intro x s1 _
  rw [andThen_assoc]
  apply andThen_congr
  intro y s2 _
  obtain ⟨v, hv⟩ := ho x y
  rw [op_result hv, andThen_R, op_result (h x y)]
  simp [hv]

/-- !(a == b) → a != b -/
theorem not_eq_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_eq/1» s) := by
  unfold «not_eq/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_ne, Semantics.apply_eq]
      split <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, Semantics.apply_eq x y⟩
  · left; rfl

/-- !(a != b) → a == b -/
theorem not_ne_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_ne/1» s) := by
  unfold «not_ne/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_ne, Semantics.apply_eq]
      split <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, apply_ne x y⟩
  · left; rfl

/-- !(a < b) → a >= b: the term order is total, so `>=` is `<` negated. -/
theorem not_lt_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_lt/1» s) := by
  unfold «not_lt/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_ge, apply_lt]
      cases Term.compare (Term.fuel x y) x y <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, apply_lt x y⟩
  · left; rfl

/-- !(a > b) → a <= b -/
theorem not_gt_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_gt/1» s) := by
  unfold «not_gt/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_le, apply_gt]
      cases Term.compare (Term.fuel x y) x y <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, apply_gt x y⟩
  · left; rfl

/-- !(a <= b) → a > b -/
theorem not_le_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_le/1» s) := by
  unfold «not_le/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_gt, apply_le]
      cases Term.compare (Term.fuel x y) x y <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, apply_le x y⟩
  · left; rfl

/-- !(a >= b) → a < b -/
theorem not_ge_spec (s : Term) (hc : Term.Canonical s) : Spec s («not_ge/1» s) := by
  unfold «not_ge/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => eval_not_cmp _ _ _ _ env st ?_ ?_⟩
    · intro x y
      rw [apply_lt, apply_ge]
      cases Term.compare (Term.fuel x y) x y <;> simp [Term.true, Term.false]
    · exact fun x y => ⟨_, apply_ge x y⟩
  · left; rfl

/-- x != x → false -/
theorem ne_same_spec (s : Term) (hc : Term.Canonical s) : Spec s («ne_same/1» s) := by
  unfold «ne_same/1»
  split
  · rename_i x y
    rcases andAlso_bool (bb := false) (exact_bool x y) (total_bool x) with h | h
    · right
      obtain ⟨hx, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h
      have same : x = y := same_of_exact (by simp_all) (by simp_all) hx
      subst same
      refine ⟨.tuple #[.atom "lit", .atom "false"],
        by simp [ht, bind, Except.bind, pure, Except.pure, Term.true], by simp, fun env hm st => ?_⟩
      obtain ⟨v, hv⟩ := total_spec x ht env hm st
      simp only [eval_op, hv, andThen_R, eval_lit]
      arith
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- x != true → !x -/
theorem ne_true_spec (s : Term) (hc : Term.Canonical s) : Spec s («ne_true/1» s) := by
  unfold «ne_true/1»
  boolean_rule .tuple #[.atom "not", x],
    rw [eval_op, eval_not]
    apply andThen_congr
    on_boolean

/-- x != false → x -/
theorem ne_false_spec (s : Term) (hc : Term.Canonical s) : Spec s («ne_false/1» s) := by
  unfold «ne_false/1»
  boolean_rule x,
    rw [eval_op]
    apply andThen_self
    on_boolean

/-- if c, do: true, else: e → c || e, for a boolean `c` -/
theorem if_true_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_true/1» s) := by
  unfold «if_true/1»
  split
  · rename_i x e
    rcases boolean_bool x with hb | hb
    · right
      refine ⟨.tuple #[.atom "or", x, e], by simp [hb, pure, Except.pure, Term.true],
        by simp_all, fun env _ st => ?_⟩
      rw [eval_if, eval_or]
      apply andThen_congr
      intro v s1 he
      rcases boolean_spec x hb env st v s1 he with rfl | rfl <;> simp
    · left; simp [hb, pure, Except.pure, Term.false]
  · left; rfl

/-- if c, do: t, else: false → c && t, for a boolean `c` -/
theorem if_false_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_false/1» s) := by
  unfold «if_false/1»
  split
  · rename_i x t
    rcases boolean_bool x with hb | hb
    · right
      refine ⟨.tuple #[.atom "and", x, t], by simp [hb, pure, Except.pure, Term.true],
        by simp_all, fun env _ st => ?_⟩
      rw [eval_if, eval_and]
      apply andThen_congr
      intro v s1 he
      rcases boolean_spec x hb env st v s1 he with rfl | rfl <;> simp
    · left; simp [hb, pure, Except.pure, Term.false]
  · left; rfl

/-- if c, do: false, else: e → !c && e -/
theorem if_not_and_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_not_and/1» s) := by
  unfold «if_not_and/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    rw [eval_if, eval_and, eval_not, andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- if c, do: t, else: true → !c || t -/
theorem if_not_or_spec (s : Term) (hc : Term.Canonical s) : Spec s («if_not_or/1» s) := by
  unfold «if_not_or/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    rw [eval_if, eval_or, eval_not, andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- if a, do: (if b, do: x, else: e), else: e → if a && b, do: x, else: e -/
theorem nested_and_spec (s : Term) (hc : Term.Canonical s) : Spec s («nested_and/1» s) := by
  unfold «nested_and/1»
  split
  · rename_i a b x e1 e2
    rcases exact_bool e1 e2 with h | h
    · right
      have same : e1 = e2 := same_of_exact (by simp_all) (by simp_all) h
      subst same
      refine ⟨.tuple #[.atom "if", .tuple #[.atom "and", a, b], x, e1], by simp [h, pure, Except.pure, Term.true], by simp_all, fun env _ st => ?_⟩
      rw [eval_if, eval_if, eval_and, andThen_assoc]
      apply andThen_congr
      intro v s1 _
      cases hv : truthy v <;> simp [hv, eval_if]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- if a, do: x, else: (if b, do: x, else: e) → if a || b, do: x, else: e -/
theorem nested_or_spec (s : Term) (hc : Term.Canonical s) : Spec s («nested_or/1» s) := by
  unfold «nested_or/1»
  split
  · rename_i a x1 b x2 e
    rcases exact_bool x1 x2 with h | h
    · right
      have same : x1 = x2 := same_of_exact (by simp_all) (by simp_all) h
      subst same
      refine ⟨.tuple #[.atom "if", .tuple #[.atom "or", a, b], x1, e], by simp [h, pure, Except.pure, Term.true], by simp_all, fun env _ st => ?_⟩
      rw [eval_if, eval_if, eval_or, andThen_assoc]
      apply andThen_congr
      intro v s1 _
      cases hv : truthy v <;> simp [hv, eval_if]
    · left; simp [h, pure, Except.pure, Term.false]
  · left; rfl

/-- a && (b && c) → (a && b) && c -/
theorem and_assoc_spec (s : Term) (hc : Term.Canonical s) : Spec s («and_assoc/1» s) := by
  unfold «and_assoc/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    simp only [eval_and]
    rw [andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

/-- a || (b || c) → (a || b) || c -/
theorem or_assoc_spec (s : Term) (hc : Term.Canonical s) : Spec s («or_assoc/1» s) := by
  unfold «or_assoc/1»
  split
  · refine .inr ⟨_, rfl, by simp_all, fun env _ st => ?_⟩
    simp only [eval_or]
    rw [andThen_assoc]
    apply andThen_congr
    intro v s1 _
    cases hv : truthy v <;> simp [hv]
  · left; rfl

theorem rewrite_spec (r s : Term) (hc : Term.Canonical s) : Spec s («rewrite/2» r s) := by
  unfold «rewrite/2»
  split
  all_goals first
    | (left; rfl)
    | exact add_zero_spec _ hc
    | exact mul_zero_spec _ hc
    | exact add_comm_spec _ hc
    | exact if_same_spec _ hc
    | exact fold_add_spec _ hc
    | exact mul_one_spec _ hc
    | exact sub_zero_spec _ hc
    | exact sub_same_spec _ hc
    | exact eq_same_spec _ hc
    | exact if_not_spec _ hc
    | exact if_lit_spec _ hc
    | exact if_negate_spec _ hc
    | exact and_lit_spec _ hc
    | exact or_lit_spec _ hc
    | exact and_same_spec _ hc
    | exact or_same_spec _ hc
    | exact not_not_spec _ hc
    | exact eq_true_spec _ hc
    | exact eq_false_spec _ hc
    | exact if_bool_spec _ hc
    | exact and_true_spec _ hc
    | exact or_false_spec _ hc
    | exact if_or_spec _ hc
    | exact if_and_spec _ hc
    | exact not_eq_spec _ hc
    | exact not_ne_spec _ hc
    | exact not_lt_spec _ hc
    | exact not_gt_spec _ hc
    | exact not_le_spec _ hc
    | exact not_ge_spec _ hc
    | exact ne_same_spec _ hc
    | exact ne_true_spec _ hc
    | exact ne_false_spec _ hc
    | exact if_true_spec _ hc
    | exact if_false_spec _ hc
    | exact if_not_and_spec _ hc
    | exact if_not_or_spec _ hc
    | exact nested_and_spec _ hc
    | exact nested_or_spec _ hc
    | exact and_assoc_spec _ hc
    | exact or_assoc_spec _ hc
    | exact match_var_spec _ hc
    | exact case_subject_spec _ hc
    | exact match_self_spec _ hc
    | exact match_same_spec _ hc

/-! Congruence. -/

theorem bind_pure_ok {r : Except Exception Term} {f : Term → Term} {t : Term}
    (h : (r >>= fun x => pure (f x)) = .ok t) : ∃ x, r = .ok x ∧ t = f x := by
  cases r with
  | error _ => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, by simpa [bind, Except.bind, pure, Except.pure] using h.symm⟩

/-- Rewriting a subexpression to one that evaluates alike, in every
environment and state, leaves the whole expression evaluating alike.
This is what lets a rule proved at the root apply anywhere, under a
binder too: what a `case` or a clause binds keeps the environment a map. -/
theorem replace_congr (t p a b : Term)
    (same : ∀ env, MapEnv env → ∀ s, «eval/3» a env s = «eval/3» b env s) :
    ∀ ta tb, «replace/3» t p a = .ok ta → «replace/3» t p b = .ok tb →
      ∀ env, MapEnv env → ∀ s, «eval/3» ta env s = «eval/3» tb env s := by
  induction t, p using «replace/3».induct with
  | case1 x =>
    intro ta tb ha hb env hp
    simp only [«replace/3», pure, Except.pure, Except.ok.injEq] at ha hb
    subst ha hb
    exact same env hp
  | case2 _ _ _ _ ih | case3 _ _ _ _ ih | case4 _ _ ih | case5 _ _ _ ih | case6 _ _ _ ih
  | case7 _ _ _ ih | case8 _ _ _ ih | case9 _ _ _ _ ih | case10 _ _ _ _ ih
  | case11 _ _ _ _ ih | case12 _ _ _ ih | case15 _ _ _ _ ih | case16 _ _ _ ih
  | case17 _ _ _ ih | case18 _ _ ih =>
    intro ta tb ha hb env hp
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2 env hp
    intro s
    simp only [eval_op, eval_not, eval_and, eval_or, eval_if, eval_case, eval_match, eval_cons,
      eval_tuple, e]
  | case13 sb c path ih =>
    intro ta tb ha hb env hp
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    intro s
    obtain ⟨en, rfl⟩ := map_env hp
    rw [eval_case, eval_case]
    apply andThen_congr
    intro v s1 _
    simp only [map_put, bind, Except.bind]
    exact ih x1 x2 h1 h2 _ (map_is_map _) s1
  | case14 pt t e path ih =>
    intro ta tb ha hb env hp
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    intro s
    obtain ⟨en, rfl⟩ := map_env hp
    rw [eval_match, eval_match, map_get]
    simp only [bind, Except.bind]
    rcases match_keeps pt ((Term.mapLookup en (.integer 0)).getD (.atom "nil")) (.map en) en rfl with hk | ⟨e1, hk, -⟩
    · rw [hk]; rfl
    · rw [hk]
      dsimp only
      exact ih x1 x2 h1 h2 _ (map_is_map _) s
  | case19 t p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 =>
    intro ta tb ha
    exfalso
    unfold «replace/3» at ha
    split at ha
    all_goals first
      | exact n0 rfl | exact n1 _ _ _ _ rfl rfl | exact n2 _ _ _ _ rfl rfl
      | exact n3 _ _ rfl rfl | exact n4 _ _ _ rfl rfl | exact n5 _ _ _ rfl rfl
      | exact n6 _ _ _ rfl rfl | exact n7 _ _ _ rfl rfl | exact n8 _ _ _ _ rfl rfl
      | exact n9 _ _ _ _ rfl rfl | exact n10 _ _ _ _ rfl rfl
      | exact n11 _ _ _ rfl rfl | exact n12 _ _ _ rfl rfl
      | exact n13 _ _ _ _ rfl rfl | exact n14 _ _ _ _ rfl rfl
      | exact n15 _ _ _ rfl rfl | exact n16 _ _ _ rfl rfl
      | exact n17 _ _ rfl rfl
      | simp at ha

/-! A step rewrites in context; `check/2` chains the steps. -/

theorem step_spec (t st : Term) (hc : Term.Canonical t) (hst : Term.Canonical st) :
    «step/2» t st = .ok (.atom "error") ∨
    ∃ t', «step/2» t st = .ok (.tuple #[.atom "ok", t']) ∧ Term.Canonical t' ∧ Kept t t' := by
  unfold «step/2»
  split
  · rename_i rule path
    rcases at_spec t path hc with ha | ⟨s, ha, hcs, hr, hn⟩
    · left; simp [ha, bind, Except.bind]
    · rcases rewrite_spec rule s hcs with hw | ⟨s2, hw, hcs2, kept⟩
      · left; simp [ha, hw, bind, Except.bind]
      · right
        obtain ⟨t', ht', hct'⟩ := hn s2 hcs2
        exact ⟨t', by simp [ha, hw, ht', bind, Except.bind, pure, Except.pure], hct',
          replace_congr t path s s2 kept t t' hr ht'⟩
  · -- Backwards: `lhs` rewrites to the subexpression in place, so it
    -- evaluates as that does.
    rename_i rule path lhs
    have hcl : Term.Canonical lhs := by simp_all
    rcases at_spec t path hc with ha | ⟨s, ha, hcs, hr, hn⟩
    · left; simp [ha, bind, Except.bind]
    · rcases rewrite_spec rule lhs hcl with hw | ⟨s2, hw, hcs2, kept⟩
      · left; simp [ha, hw, bind, Except.bind]
      · by_cases same : s2 = s
        · subst same
          right
          obtain ⟨t', ht', hct'⟩ := hn lhs hcl
          exact ⟨t', by simp [ha, hw, ht', bind, Except.bind, pure, Except.pure], hct',
            replace_congr t path s2 lhs (fun env hm st => (kept env hm st).symm) t t' hr ht'⟩
        · left
          have ne : Term.compareExact (Term.fuel s2 s) s2 s ≠ .eq :=
            fun e => same (Term.eq_of_canonical hcs2 hcs e)
          simp [ha, hw, bind, Except.bind, Erlang.erlang.«=:=/2», ne, Term.false]
  · left; rfl

theorem check_spec (steps t : Term) (hc : Term.Canonical t) (hs : Term.Canonical steps) :
    «check/2» t steps = .ok (.atom "error") ∨
    ∃ f, «check/2» t steps = .ok (.tuple #[.atom "ok", f]) ∧ Term.Canonical f ∧ Kept t f := by
  induction t, steps using «check/2».induct with
  | case1 t => exact .inr ⟨t, by simp [«check/2», pure, Except.pure], hc, fun _ _ _ => rfl⟩
  | case2 t st steps ih =>
    have hst : Term.Canonical st := by cases hs; assumption
    have hsteps : Term.Canonical steps := by cases hs; assumption
    rcases step_spec t st hc hst with h | ⟨t', h, hct', kept⟩
    · left; simp [«check/2», h, bind, Except.bind, pure, Except.pure]
    · rcases ih t' hct' hsteps with hk | ⟨f, hk, hcf, kept'⟩
      · left; simp [«check/2», h, hk, bind, Except.bind]
      · right
        exact ⟨f, by simp [«check/2», h, hk, bind, Except.bind], hcf,
          fun env hm st => (kept env hm st).trans (kept' env hm st)⟩
  | case3 t steps n0 n1 =>
    left
    unfold «check/2»
    split
    · exact (n0 rfl).elim
    · exact (n1 _ _ rfl).elim
    · rfl

theorem check_sound (e steps env st : Term) (hc : Term.Canonical e)
    (hs : Term.Canonical steps)
    (requires : «check_sound:requires/4» e steps env st = .ok Term.true) :
    «check_sound:ensures/4» e steps env st = .ok Term.true := by
  unfold «check_sound:requires/4» at requires
  unfold «check_sound:ensures/4» «kept?/4»
  rcases check_spec steps e hc hs with h | ⟨f, h, -, kept⟩
  · simp [h, pure, Except.pure]
  · have same : «outcome/3» f env st = «outcome/3» e env st :=
      outcome_congr (kept env requires st).symm
    obtain ⟨o, ho⟩ := outcome_ret e env st
    simp [h, same, ho]

/-! The whole trusted path, from the AST read to the AST printed. -/

open Elixir.Burnish.Rewrite in
/-- What the validator decides: it refuses, or the original and the
printed AST both lower, the printed one to a term that evaluates as the
original's does. Canonicity makes its `===` Lean's equality. -/
theorem valid_spec (ast steps printed : Term) (ha : Term.Canonical ast)
    (hs : Term.Canonical steps) (hp : Term.Canonical printed) :
    «valid?/3» ast steps printed = .ok (.atom "false") ∨
    ∃ core f, «valid?/3» ast steps printed = .ok (.atom "true") ∧
      Elixir.Burnish.Lower.«lower/1» ast = .ok (.tuple ⟨[.atom "ok", core]⟩) ∧
      Elixir.Burnish.Lower.«lower/1» printed = .ok (.tuple ⟨[.atom "ok", f]⟩) ∧ Kept core f := by
  obtain ⟨la, hla⟩ := Lowering.lower_returns ast
  obtain ⟨lp, hlp⟩ := Lowering.lower_returns printed
  unfold «valid?/3» «lowers_to?/2»
  simp only [hla, hlp, bind, Except.bind]
  split
  · next core =>
    have hcore := Lowering.lower_canonical ast ha core hla
    rcases check_spec steps core hcore hs with hk | ⟨f, hk, hcf, kept⟩
    · left
      simp [hk, pure, Except.pure]
    · simp only [hk]
      split
      · next back =>
        have hb := Lowering.lower_canonical printed hp back hlp
        by_cases e : back = f
        · subst e
          right
          exact ⟨core, back, by simp [Erlang.erlang.«=:=/2»], rfl, rfl, kept⟩
        · left
          have ne : Term.compareExact (Term.fuel back f) back f ≠ .eq :=
            fun h => e (Term.eq_of_canonical hb hcf h)
          simp [Erlang.erlang.«=:=/2», ne, Term.false]
      · left; rfl
  · left; rfl

theorem valid_sound (ast steps printed env st : Term) (ha : Term.Canonical ast)
    (hs : Term.Canonical steps) (hp : Term.Canonical printed)
    (requires : «valid_sound:requires/5» ast steps printed env st = .ok Term.true) :
    «valid_sound:ensures/5» ast steps printed env st = .ok Term.true := by
  unfold «valid_sound:requires/5» at requires
  unfold «valid_sound:ensures/5» «replaces?/5»
  rcases valid_spec ast steps printed ha hs hp with hv | ⟨core, f, hv, hla, hlp, kept⟩
  · simp [hv, bind, Except.bind, pure, Except.pure]
  · have same : «outcome/3» f env st = «outcome/3» core env st :=
      outcome_congr (kept env requires st).symm
    obtain ⟨o, ho⟩ := outcome_ret core env st
    simp [hv, hla, hlp, same, ho, bind, Except.bind]

open Elixir.Burnish.Rewrite in
theorem validated_ok {a s x p : Term}
    (h : «validated/3» a s x = .ok (.tuple ⟨[.atom "ok", p]⟩)) :
    «valid?/3» a s p = .ok (.atom "true") := by
  unfold «validated/3» at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · split at h
    · simp [pure, Except.pure] at h
      subst h
      simp_all
    · simp [pure, Except.pure] at h

open Elixir.Burnish.Rewrite in
/-- What `rewrite/2` returns, the validator accepted. -/
theorem rewrite_ok {a s p : Term}
    (h : Elixir.Burnish.Rewrite.«rewrite/2» a s = .ok (.tuple ⟨[.atom "ok", p]⟩)) :
    «valid?/3» a s p = .ok (.atom "true") := by
  unfold Elixir.Burnish.Rewrite.«rewrite/2» at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | exact validated_ok h
    | (simp [pure, Except.pure] at h; done)
    | simp at h

theorem rewrite_valid (ast steps : Term)
    (requires : «rewrite_valid:requires/2» ast steps = .ok Term.true) :
    «rewrite_valid:ensures/2» ast steps = .ok Term.true := by
  unfold «rewrite_valid:requires/2» at requires
  unfold «rewrite_valid:ensures/2» «validated?/2»
  obtain ⟨r, hr⟩ : ∃ r, Elixir.Burnish.Rewrite.«rewrite/2» ast steps = .ok r := by
    cases h : Elixir.Burnish.Rewrite.«rewrite/2» ast steps with
    | error e =>
      rw [h] at requires
      simp [bind, Except.bind] at requires
    | ok r => exact ⟨r, rfl⟩
  rw [hr] at requires ⊢
  simp only [Lynx.Except.ok_bind] at requires ⊢
  split at requires
  · next p => exact rewrite_ok hr
  · simp [pure, Except.pure] at requires

end CheckLaws
