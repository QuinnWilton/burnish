module

public import Elixir.Burnish.SubjectLawsTest
public import Semantics.Core
public import Lowering
public import Terms

@[expose] public section

/-!
`Core.eval/3` binds a `case`'s subject under `0` while it runs the
clauses, a binding Elixir does not have. No lowered code can tell.

`Blind` is code that reads `0` only inside a `case` of its own: a
`case`'s clauses run with `0` rebound, so only its subject must be
blind. Such code evaluates the same whatever `0` holds (`blind_eval`):
a variable is an atom, never `0`, and `visible/2` drops `0` before a
call sees its environment. Everything `lower/1` gives is blind
(`lower_blind`), as `{:match, ...}`, `{:subject}` and `{:fail}` appear
only in the clauses of the `case` it builds around them.
-/

namespace SubjectLaws

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.SubjectLawsTest
open Semantics

/-- Code that reads the subject, under `0`, only inside a `case` of its
own. -/
inductive Blind : Term → Prop
  | lit (v : Term) : Blind (.tuple ⟨[.atom "lit", v]⟩)
  | var (s : String) : Blind (.tuple ⟨[.atom "var", .atom s]⟩)
  | call (c : Term) : Blind (.tuple ⟨[.atom "call", c]⟩)
  | op (o a b : Term) : Blind a → Blind b → Blind (.tuple ⟨[.atom "op", o, a, b]⟩)
  | not (a : Term) : Blind a → Blind (.tuple ⟨[.atom "not", a]⟩)
  | and (a b : Term) : Blind a → Blind b → Blind (.tuple ⟨[.atom "and", a, b]⟩)
  | or (a b : Term) : Blind a → Blind b → Blind (.tuple ⟨[.atom "or", a, b]⟩)
  | if (c t e : Term) : Blind c → Blind t → Blind e → Blind (.tuple ⟨[.atom "if", c, t, e]⟩)
  | case (s c : Term) : Blind s → Blind (.tuple ⟨[.atom "case", s, c]⟩)
  | cons (h t : Term) : Blind h → Blind t → Blind (.tuple ⟨[.atom "cons", h, t]⟩)
  | tuple (l : Term) : Blind l → Blind (.tuple ⟨[.atom "tuple", l]⟩)

/-- Binding a key twice keeps the second binding, where the first was. -/
theorem mapPut_mapPut (k v w : Term) (es : List (Term × Term)) :
    Term.mapPut k v (Term.mapPut k w es) = Term.mapPut k v es := by
  induction es with
  | nil => simp [Term.mapPut]
  | cons e rest ih =>
    by_cases h : Term.compareExact (Term.fuel k e.1) k e.1 = .eq
    · simp [Term.mapPut, Term.equalExact_eq_decide, h]
    · simp [Term.mapPut, Term.equalExact_eq_decide, h, ← ih]

/-- Removing a key forgets that it was bound. -/
theorem filter_mapPut (k v : Term) (es : List (Term × Term)) :
    (Term.mapPut k v es).filter (fun e => !Term.equalExact (Term.fuel k e.1) k e.1) =
      es.filter (fun e => !Term.equalExact (Term.fuel k e.1) k e.1) := by
  induction es with
  | nil => simp [Term.mapPut]
  | cons e rest ih =>
    by_cases h : Term.compareExact (Term.fuel k e.1) k e.1 = .eq
    · simp [Term.mapPut, Term.equalExact_eq_decide, h] at ih ⊢
    · simp [Term.mapPut, Term.equalExact_eq_decide, h] at ih ⊢
      exact ih

/-- No call sees the subject. -/
theorem visible_put (c x : Term) (es : List (Term × Term)) :
    «visible/2» c (.map (Term.mapPut (.integer 0) x es)) = «visible/2» c (.map es) := by
  unfold «visible/2»
  simp only [Erlang.maps.«remove/2»]
  rw [filter_mapPut]

/-- A variable is no subject. -/
theorem get_put (s : String) (x : Term) (es : List (Term × Term)) :
    Elixir.Map.«get/2» (.map (Term.mapPut (.integer 0) x es)) (.atom s) =
      Elixir.Map.«get/2» (.map es) (.atom s) := by
  have h := Term.mapLookup_mapPut es (.integer 0) x (.atom s)
  simp [Term.mapLookup] at h
  simp [Elixir.Map.«get/2», Elixir.Map.«get/3», Term.getMapKeys, h]

/-- Code blind to the subject evaluates the same whatever `0` holds. -/
theorem blind_eval {t : Term} (h : Blind t) :
    ∀ x es s, «eval/3» t (.map (Term.mapPut (.integer 0) x es)) s = «eval/3» t (.map es) s := by
  induction h with
  | lit v => intro x es s; simp
  | var n => intro x es s; rw [eval_var, eval_var, get_put]
  | call c => intro x es s; rw [eval_call, eval_call]; unfold «call/3»; simp only [visible_put]
  | op o a b _ _ iha ihb => intro x es s; rw [eval_op, eval_op]; simp only [iha, ihb]
  | not a _ iha => intro x es s; rw [eval_not, eval_not]; simp only [iha]
  | and a b _ _ iha ihb => intro x es s; rw [eval_and, eval_and]; simp only [iha, ihb]
  | or a b _ _ iha ihb => intro x es s; rw [eval_or, eval_or]; simp only [iha, ihb]
  | «if» c t e _ _ _ ihc iht ihe => intro x es s; rw [eval_if, eval_if]; simp only [ihc, iht, ihe]
  | case sub cl _ ihs =>
    intro x es s
    rw [eval_case, eval_case, ihs]
    simp [Erlang.maps.«put/3», mapPut_mapPut]
  | cons a b _ _ iha ihb => intro x es s; rw [eval_cons, eval_cons]; simp only [iha, ihb]
  | tuple l _ ihl => intro x es s; rw [eval_tuple, eval_tuple]; simp only [ihl]


open Elixir.Burnish.Lower Lowering

theorem opaque_blind {x t : Term} (h : «opaque/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «opaque/1» at h
  obtain ⟨y, hy, -⟩ := called_spec x
  rcases binds_bool x with hb | hb <;> simp [hb, hy] at h
  subst h
  exact .call _

theorem literal_blind {x t : Term} (h : «literal/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «literal/1» at h
  cases x <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»] at h
  all_goals first
    | exact opaque_blind h
    | (subst h; exact .lit _)
    | (split at h <;> simp at h <;> first | exact opaque_blind h | (subst h; exact .lit _))

theorem variable_blind {s : String} {c t : Term}
    (h : «variable/2» (.atom s) c = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «variable/2» at h
  split at h
  · rcases readable_bool s with hr | hr <;>
      simp [hr, Term.isMember, pure, Except.pure] at h
    subst h
    exact .var _
  · simp at h

theorem scope_blind {r c t : Term} (hr : ∀ t', r = .tuple ⟨[.atom "ok", t']⟩ → Blind t')
    (h : «scope/2» r c = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «scope/2» at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Term.tuple.injEq] at h
    simp at h
    subst h
    exact hr _ rfl
  · obtain ⟨y, hy, -⟩ := called_spec c
    simp [hy, pure, Except.pure] at h
    subst h
    exact .call _

theorem matched_blind {code s p1 b1 p2 b2 t : Term} (hs : Blind s)
    (h : «matched/6» code s p1 b1 p2 b2 = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «matched/6» at h
  obtain ⟨r2, hr2⟩ := clause_returns p2 b2 (.tuple #[.atom "ok", .tuple #[.atom "fail"]])
  obtain ⟨r1, hr1⟩ := clause_returns p1 b1 r2
  rw [hr2] at h
  simp only [bind, Except.bind, hr1] at h
  split at h
  · simp at h; subst h; exact .case _ _ hs
  · exact opaque_blind h

theorem binding_blind {k p s t r : Term} (hs : Blind s)
    (h : «binding/4» k p s t = .ok (.tuple ⟨[.atom "ok", r]⟩)) : Blind r := by
  unfold «binding/4» at h
  split at h
  · obtain ⟨c, hc⟩ := clause_returns p t (.tuple #[.atom "ok", .tuple #[.atom "subject"]])
    simp only [bind, Except.bind, hc] at h
    split at h
    · simp at h; subst h; exact .case _ _ hs
    · simp at h
  · simp at h

theorem withed_blind {r code t : Term} (hr : ∀ x, r = .tuple ⟨[.atom "ok", x]⟩ → Blind x)
    (h : «withed/2» r code = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Blind t := by
  unfold «withed/2» at h
  split at h
  · simp at h; subst h; exact hr _ rfl
  · exact opaque_blind h


/-- A clause of `lower/1` that returned: what it built is blind, its
parts by `ih`. -/
macro "blind_clause" h:ident : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  try simp only [atom_or_binary_eq, Lynx.Except.guard_ok] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact opaque_blind $h
    | exact literal_blind $h
    | (refine matched_blind ?_ $h)
    | (refine binding_blind ?_ $h)
    | (refine withed_blind ?_ $h; intro _ e; subst e; simp_all)
    | (simp at $h:ident; done)
    | (simp at $h:ident; subst $h; repeat' constructor)
  all_goals (try (first
    | (refine scope_blind ?_ (by assumption); simp_all; done)
    | (simp_all; done)))))

-- What `lower/1` gives reads the subject only inside a `case` of its
-- own. A case per clause of `lower/1`, more than Lean's default budget.
set_option maxHeartbeats 4000000 in
theorem lower_blind (x : Term) :
    ∀ t, «lower/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩) → Blind t := by
  induction x using «lower/1».induct with
  | case1 m v ih =>
    intro t h
    rw [«lower/1».eq_def] at h
    simp only at h
    exact ih t h
  | case2 x nb ih =>
    intro t h
    rw [«lower/1».eq_def] at h
    split at h
    · exact (nb _ _ rfl).elim
    · dsimp only at h
      split at h
      · next n md c _ =>
        obtain ⟨v, hv⟩ := atoms_returns n c
        rw [hv, Lynx.Except.guard_ok] at h
        split at h
        · obtain ⟨⟨s, rfl⟩, -⟩ := atoms_both hv
          exact variable_blind h
        · clear hv
          try dsimp only at h
          split at h <;> (try injections) <;> (try injections) <;> (try subst_vars) <;>
            (try simp only at ih) <;> blind_clause h
      · try dsimp only at h
        split at h <;> (try subst_vars) <;> (try simp only at ih) <;> blind_clause h


theorem subject_unseen (code env x s : Term)
    (requires : «subject_unseen:requires/4» code env x s = .ok Term.true) :
    «subject_unseen:ensures/4» code env x s = .ok Term.true := by
  obtain ⟨es, rfl⟩ : ∃ es, env = .map es := by
    simp only [«subject_unseen:requires/4», Erlang.erlang.«is_map/1»] at requires
    split at requires
    · exact ⟨_, rfl⟩
    · simp [Term.true] at requires
  obtain ⟨r, hr⟩ := lower_returns code
  simp only [«subject_unseen:ensures/4», «unseen?/4», hr, bind, Except.bind]
  split
  · rename_i _ t
    have same : Elixir.Burnish.Test.Outcome.«outcome/3» t (.map (Term.mapPut (.integer 0) x es)) s =
        Elixir.Burnish.Test.Outcome.«outcome/3» t (.map es) s := by
      simp [Elixir.Burnish.Test.Outcome.«outcome/3», blind_eval (lower_blind code t hr) x es s]
    obtain ⟨v, hv⟩ := outcome_ret t (.map es) s
    simp [Erlang.maps.«put/3», same, hv, Erlang.erlang.«=:=/2», Term.true]
  · rfl

end SubjectLaws
