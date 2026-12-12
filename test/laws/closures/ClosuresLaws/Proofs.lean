module

public import Elixir.Burnish.ClosuresLawsTest
public import Erlang.program
public import Semantics.Core
public import Analyses

@[expose] public section

/-!
A closure's body as a core binder, `{:map, xs, {:fn, x, body}}`, would
mean what Elixir's enumeration of a list with a closure gives: the
body's outcome for each element in turn, with `x` bound to it and the
state threaded through, the first raise ending the map. The closure
Lynx translates is a pure Lean function the dispatcher calls (the
`.pure` lemma Lynx generates for it), so `:lists.mapfoldl/3` over a
proper list runs it once per element, in order, and the law holds for
any body at all, by induction on the list (`mapfoldl_core`).

Fusing `Enum.map(Enum.map(xs, f), g)` into one pass reorders the runs
of the two bodies, which shows only if the first makes a call or
raises. `total?/1` says it does neither, and its value is the same in
every state (`Semantics.total_const`), so a total first body maps the
list to a proper list whatever runs between (`map_total`), and the
fused map is the two maps for any second body at all (`fusion`).
The other way round, a total second body maps whatever list the first
returns, which is proper (`core_map_proper`), in every state, so
running it at once or after the first map shows nothing, for any first
body at all (`fusion_second`).

`fromCore` says what the enumeration returns for each result of the
core's map: a map that returned gives its list and state, and an
outcome that is no result (a caught raise, a term that is no
expression) is thrown out of the closure and caught as itself.
-/

namespace ClosuresLaws

open Lynx
open Elixir.Burnish.ClosuresLawsTest

/-- The closure `elixir_map/5` hands to `Enum.map_reduce/3`. -/
abbrev closure (x body env : Term) : Term :=
  .function false "Elixir.Burnish.ClosuresLawsTest" "-elixir_map/5-fun-0-" 2 #[x, body, env]

/-- What `:lists.mapfoldl/3` gives, from what `core_map/5` gives. -/
def fromCore : Except Exception Term → Except Exception Term
  | .ok (.tuple ⟨[.tuple ⟨[.atom "ok", rs]⟩, s2]⟩) => .ok (.tuple #[rs, s2])
  | .ok other => .error (.throw (.tuple #[.atom "stopped", other]))
  | .error e => .error e

/-- An outcome that is no result is thrown out of the closure. -/
theorem fromCore_bad {c : Term} (hg : ¬ ∃ rs s2, c = .tuple #[.tuple #[.atom "ok", rs], s2]) :
    fromCore (.ok c) = .error (.throw (.tuple #[.atom "stopped", c])) := by
  unfold fromCore
  split
  · rename_i rs s2 heq
    simp only [Except.ok.injEq] at heq
    exact absurd ⟨rs, s2, heq⟩ hg
  · simp_all
  · simp at *

/-- `:lists.mapfoldl/3` over a proper list, running the closure, is the core's map. -/
theorem mapfoldl_core (d : Nat) (x body env : Term) (xs : Term) :
    ∀ s, «proper_list?/1» xs = .ok Term.true →
      Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3» (Dispatcher.ofTable Erlang.program.fun_table d)
          xs s (closure x body env) = fromCore («core_map/5» xs x body env s) := by
  induction xs using «proper_list?/1».induct with
  | case1 =>
    intro s _
    rw [Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3».eq_def, «core_map/5».eq_def]
    simp [fromCore, Erlang.erlang.«is_function/2»]
  | case2 v vs ih =>
    intro s hp
    have hp' : «proper_list?/1» vs = .ok Term.true := by
      rw [«proper_list?/1».eq_def] at hp; simpa using hp
    rw [Elixir.Enum.«-map_reduce/3-lists^mapfoldl/2-/3».eq_def, «core_map/5».eq_def]
    simp only [closure, Erlang.program.«Elixir.Burnish.ClosuresLawsTest:-elixir_map/5-fun-0-/2».pure,
      «-elixir_map/5-fun-0-/5»]
    simp only [closure] at ih
    cases hput : Erlang.maps.«put/3» x v env with
    | error e => simp [bind, Except.bind, fromCore]
    | ok e' =>
      obtain ⟨o, ho⟩ := Semantics.outcome_ret body e' s
      simp only [bind, Except.bind, ho]
      split
      · rename_i r heq
        split at heq
        · simp [pure, Except.pure] at heq
        · rename_i o' hno
          simp only [Except.error.injEq] at heq
          subst heq
          simp only [pure, Except.pure, fromCore]
      · rename_i w heq
        split at heq
        · rename_i r s1
          simp only [pure, Except.pure, Except.ok.injEq] at heq
          subst heq
          simp only
          rw [ih s1 hp']
          cases hc : «core_map/5» vs x body env s1 with
          | error e => simp [fromCore]
          | ok c =>
            by_cases hg : ∃ rs s2, c = .tuple #[.tuple #[.atom "ok", rs], s2]
            · obtain ⟨rs, s2, rfl⟩ := hg
              simp [fromCore, pure, Except.pure]
            · rw [fromCore_bad hg]
              simp only
              split
              · rename_i rs s2
                exact absurd ⟨rs, s2, rfl⟩ hg
              · exact (fromCore_bad hg).symm
        · simp at heq
  | case3 xs n1 n2 =>
    intro s hp
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]


/-- Binding a variable in an environment that is a map returns. -/
theorem put_ret {env : Term} (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) (k v : Term) :
    ∃ e', Erlang.maps.«put/3» k v env = .ok e' := by
  cases env <;> simp_all [Erlang.erlang.«is_map/1», Erlang.maps.«put/3», Term.true]

/-- The core's map over a proper list returns: an outcome is always a value. -/
theorem core_map_ret (x body env : Term) (henv : Erlang.erlang.«is_map/1» env = .ok Term.true)
    (xs : Term) : ∀ s, «proper_list?/1» xs = .ok Term.true → ∃ c, «core_map/5» xs x body env s = .ok c := by
  induction xs using «proper_list?/1».induct with
  | case1 => intro s _; rw [«core_map/5».eq_def]; simp [pure, Except.pure]
  | case2 v vs ih =>
    intro s hp
    have hp' : «proper_list?/1» vs = .ok Term.true := by
      rw [«proper_list?/1».eq_def] at hp; simpa using hp
    rw [«core_map/5».eq_def]
    obtain ⟨e', he⟩ := put_ret henv x v
    obtain ⟨o, ho⟩ := Semantics.outcome_ret body e' s
    simp only [bind, Except.bind, he, ho]
    split
    · rename_i r s1
      obtain ⟨c, hc⟩ := ih s1 hp'
      simp only [hc]
      split <;> simp [pure, Except.pure]
    · simp [pure, Except.pure]
  | case3 xs n1 n2 =>
    intro s hp
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]

/-- A proper list is a list, so `Enum.map_reduce/3` takes its list clause. -/
theorem is_list_of_proper {xs : Term} (hp : «proper_list?/1» xs = .ok Term.true) :
    Erlang.erlang.«is_list/1» xs = .ok Term.true := by
  rw [«proper_list?/1».eq_def] at hp
  split at hp <;> simp_all [Erlang.erlang.«is_list/1», Term.true]

/-- Elixir's enumeration gives what the core's map gives. -/
theorem elixir_core (d : Nat) (xs x body env s : Term)
    (hp : «proper_list?/1» xs = .ok Term.true) (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) :
    «elixir_map/5» (Dispatcher.ofTable Erlang.program.fun_table d) xs x body env s =
      «core_map/5» xs x body env s := by
  obtain ⟨c, hc⟩ := core_map_ret x body env henv xs s hp
  have hm := mapfoldl_core d x body env xs s hp
  rw [hc] at hm
  simp only [«elixir_map/5», bind, Except.bind, pure, Except.pure]
  rw [Elixir.Enum.«map_reduce/3».eq_def]
  simp only [Lynx.Except.guard, is_list_of_proper hp, Lynx.Except.tryWith_ok, Term.true]
  simp only [closure] at hm
  rw [hm]
  by_cases hg : ∃ rs s2, c = .tuple #[.tuple #[.atom "ok", rs], s2]
  · obtain ⟨rs, s2, rfl⟩ := hg
    simp [fromCore, hc]
  · rw [fromCore_bad hg, Lynx.Except.tryWith_error _ _ _ (by simp)]
    simp [Exception.classTerm, Exception.reason, hc]

theorem map_means (d : Nat) (xs x body env s : Term)
    (requires : «map_means:requires/5» xs x body env s = .ok Term.true) :
    «map_means:ensures/5» (Dispatcher.ofTable Erlang.program.fun_table d) xs x body env s = .ok Term.true := by
  simp only [«map_means:requires/5»] at requires
  have hp : «proper_list?/1» xs = .ok Term.true := by
    rw [Lynx.Except.andAlso_eq] at requires
    rcases h : «proper_list?/1» xs with e | v <;> simp_all [bind, Except.bind]
    split at requires <;> simp_all
  have henv : Erlang.erlang.«is_map/1» env = .ok Term.true := by
    rw [hp] at requires; simpa [Term.true] using requires
  obtain ⟨c, hc⟩ := core_map_ret x body env henv xs s hp
  simp [«map_means:ensures/5», elixir_core d xs x body env s hp henv, hc]

/-- Binding a variable in a map gives a map. -/
theorem put_map {env : Term} (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) (k v : Term) :
    ∃ e', Erlang.maps.«put/3» k v env = .ok e' ∧ Erlang.erlang.«is_map/1» e' = .ok Term.true := by
  cases env <;> simp_all [Erlang.erlang.«is_map/1», Erlang.maps.«put/3», Term.true]

theorem proper_cons (v vs : Term) : «proper_list?/1» (.cons v vs) = «proper_list?/1» vs := by
  rw [«proper_list?/1».eq_def]

/-- A total body maps a proper list to a proper list, in every state, making no calls. -/
theorem map_total (x b1 env : Term) (ht : Elixir.Burnish.Core.«total?/1» b1 = .ok Term.true)
    (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) (xs : Term)
    (hp : «proper_list?/1» xs = .ok Term.true) :
    ∃ rs, «proper_list?/1» rs = .ok Term.true ∧ ∀ s, «core_map/5» xs x b1 env s = .ok (Semantics.R rs s) := by
  induction xs using «proper_list?/1».induct with
  | case1 => exact ⟨.nil, by rw [«proper_list?/1».eq_def]; rfl, fun s => by rw [«core_map/5».eq_def]; rfl⟩
  | case2 v vs ih =>
    rw [proper_cons] at hp
    obtain ⟨rs, hrs, ers⟩ := ih hp
    obtain ⟨e', he, hm⟩ := put_map henv x v
    obtain ⟨r, er⟩ := Semantics.total_const b1 ht e' hm
    refine ⟨.cons r rs, by rw [proper_cons]; exact hrs, fun s => ?_⟩
    rw [«core_map/5».eq_def]
    simp [he, Semantics.outcome_of_ok (er s), ers s, pure, Except.pure]
  | case3 xs n1 n2 =>
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]

/-- Fusing the maps of a total body and any body keeps evaluation exactly. -/
theorem fusion (x b1 y b2 env : Term) (ht : Elixir.Burnish.Core.«total?/1» b1 = .ok Term.true)
    (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) (xs : Term)
    (hp : «proper_list?/1» xs = .ok Term.true) :
    ∀ s, «core_fused/7» xs x b1 y b2 env s = «core_map_map/7» xs x b1 y b2 env s := by
  induction xs using «proper_list?/1».induct with
  | case1 => intro s; rw [«core_fused/7».eq_def]; simp [«core_map_map/7», «core_map/5», pure, Except.pure]
  | case2 v vs ih =>
    intro s
    rw [proper_cons] at hp
    obtain ⟨rs, hrs, ers⟩ := map_total x b1 env ht henv vs hp
    obtain ⟨e', he, hm⟩ := put_map henv x v
    obtain ⟨r, er⟩ := Semantics.total_const b1 ht e' hm
    obtain ⟨e2, he2, -⟩ := put_map henv y r
    obtain ⟨o, ho⟩ := Semantics.outcome_ret b2 e2 s
    have hcm : «core_map/5» (.cons v vs) x b1 env s = .ok (Semantics.R (.cons r rs) s) := by
      rw [«core_map/5».eq_def]
      simp [he, Semantics.outcome_of_ok (er s), ers s, pure, Except.pure]
    simp only [«core_map_map/7», bind, Except.bind, hcm]
    rw [«core_fused/7».eq_def, «core_map/5».eq_def]
    simp only [bind, Except.bind, he, Semantics.outcome_of_ok (er s), he2, ho]
    simp only [ih hp, «core_map_map/7», ers, bind, Except.bind]
  | case3 xs n1 n2 =>
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]

theorem map_fusion (xs x b1 y b2 env s : Term)
    (requires : «map_fusion:requires/7» xs x b1 y b2 env s = .ok Term.true) :
    «map_fusion:ensures/7» xs x b1 y b2 env s = .ok Term.true := by
  simp only [«map_fusion:requires/7»] at requires
  obtain ⟨h1, ht⟩ := Semantics.andAlso_true requires
  obtain ⟨hp, hm⟩ := Semantics.andAlso_true h1
  obtain ⟨rs, hrs, ers⟩ := map_total x b1 env ht hm xs hp
  obtain ⟨c, hc⟩ := core_map_ret y b2 env hm rs s hrs
  simp [«map_fusion:ensures/7», fusion x b1 y b2 env ht hm xs hp s, «core_map_map/7», ers, hc]


/-- What the core's map returns, when it returns a list, is a proper list. -/
theorem core_map_proper (x body env : Term) (xs : Term) (hp : «proper_list?/1» xs = .ok Term.true) :
    ∀ s rs s2, «core_map/5» xs x body env s = .ok (Semantics.R rs s2) →
      «proper_list?/1» rs = .ok Term.true := by
  induction xs using «proper_list?/1».induct with
  | case1 =>
    intro s rs s2 h
    rw [«core_map/5».eq_def] at h
    simp [pure, Except.pure] at h
    obtain ⟨rfl, -⟩ := h
    rw [«proper_list?/1».eq_def]; rfl
  | case2 v vs ih =>
    intro s rs s2 h
    rw [proper_cons] at hp
    rw [«core_map/5».eq_def] at h
    cases hput : Erlang.maps.«put/3» x v env with
    | error e => simp [hput, bind, Except.bind] at h
    | ok e' =>
      obtain ⟨o, ho⟩ := Semantics.outcome_ret body e' s
      simp only [hput, ho, bind, Except.bind] at h
      split at h
      · rename_i r s1
        cases hc : «core_map/5» vs x body env s1 with
        | error e => simp [hc] at h
        | ok c =>
          simp only [hc] at h
          split at h
          · rename_i rs' s3
            simp [pure, Except.pure] at h
            obtain ⟨rfl, -⟩ := h
            rw [proper_cons]
            exact ih hp s1 rs' s3 hc
          · rename_i hno
            simp [pure, Except.pure] at h
            subst h
            exact absurd rfl (hno rs s2)
      · rename_i hno
        simp [pure, Except.pure] at h
        subst h
        exact absurd rfl (hno rs s2)
  | case3 xs n1 n2 =>
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]

/-- Fusing the maps of any body and a total body keeps evaluation exactly. -/
theorem fusion_second (x b1 y b2 env : Term) (ht : Elixir.Burnish.Core.«total?/1» b2 = .ok Term.true)
    (henv : Erlang.erlang.«is_map/1» env = .ok Term.true) (xs : Term)
    (hp : «proper_list?/1» xs = .ok Term.true) :
    ∀ s, «core_fused/7» xs x b1 y b2 env s = «core_map_map/7» xs x b1 y b2 env s := by
  induction xs using «proper_list?/1».induct with
  | case1 => intro s; rw [«core_fused/7».eq_def]; simp [«core_map_map/7», «core_map/5», pure, Except.pure]
  | case2 v vs ih =>
    intro s
    rw [proper_cons] at hp
    obtain ⟨e', he, -⟩ := put_map henv x v
    obtain ⟨o, ho⟩ := Semantics.outcome_ret b1 e' s
    rw [«core_fused/7».eq_def]
    simp only [«core_map_map/7»]
    rw [«core_map/5».eq_def]
    simp only [bind, Except.bind, he, ho]
    by_cases hg : ∃ r s1, o = Semantics.R r s1
    · obtain ⟨r, s1, rfl⟩ := hg
      obtain ⟨e2, he2, hm2⟩ := put_map henv y r
      obtain ⟨r2, er2⟩ := Semantics.total_const b2 ht e2 hm2
      simp only [he2, Semantics.outcome_of_ok (er2 s1)]
      have ih1 := ih hp s1
      simp only [«core_map_map/7», bind, Except.bind] at ih1
      obtain ⟨c, hc⟩ := core_map_ret x b1 env henv vs s1 hp
      simp only [hc] at ih1 ⊢
      by_cases hgc : ∃ rs s2, c = Semantics.R rs s2
      · obtain ⟨rs, s2, rfl⟩ := hgc
        have hrs := core_map_proper x b1 env vs hp s1 rs s2 hc
        obtain ⟨rs', -, ers'⟩ := map_total y b2 env ht henv rs hrs
        simp only [ers'] at ih1
        simp only [ih1, pure, Except.pure]
        rw [«core_map/5».eq_def]
        simp only [bind, Except.bind, he2, Semantics.outcome_of_ok (er2 s2), ers']
        rfl
      · split at ih1
        · rename_i rs s2
          exact absurd ⟨rs, s2, rfl⟩ hgc
        · simp only [ih1, pure, Except.pure]
    · split
      · rename_i r s1
        exact absurd ⟨r, s1, rfl⟩ hg
      · simp only [pure, Except.pure]
  | case3 xs n1 n2 =>
    rw [«proper_list?/1».eq_def] at hp
    split at hp <;> simp_all [Term.true]

theorem map_fusion_total_second (xs x b1 y b2 env s : Term)
    (requires : «map_fusion_total_second:requires/7» xs x b1 y b2 env s = .ok Term.true) :
    «map_fusion_total_second:ensures/7» xs x b1 y b2 env s = .ok Term.true := by
  simp only [«map_fusion_total_second:requires/7»] at requires
  obtain ⟨h1, ht⟩ := Semantics.andAlso_true requires
  obtain ⟨hp, hm⟩ := Semantics.andAlso_true h1
  rw [«map_fusion_total_second:ensures/7», fusion_second x b1 y b2 env ht hm xs hp s]
  obtain ⟨c, hc⟩ := core_map_ret x b1 env hm xs s hp
  by_cases hg : ∃ rs s2, c = Semantics.R rs s2
  · obtain ⟨rs, s2, rfl⟩ := hg
    obtain ⟨rs', -, ers'⟩ := map_total y b2 env ht hm rs (core_map_proper x b1 env xs hp s rs s2 hc)
    simp [«core_map_map/7», hc, ers']
  · have hmm : «core_map_map/7» xs x b1 y b2 env s = .ok c := by
      simp only [«core_map_map/7», hc, bind, Except.bind]
      split
      · rename_i rs s2
        exact absurd ⟨rs, s2, rfl⟩ hg
      · rfl
    simp [hmm]

end ClosuresLaws
