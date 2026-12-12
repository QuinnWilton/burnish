module

public import Elixir.Burnish.ClosuresLawsTest
public import Erlang.program
public import Semantics.Core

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
    simp [fromCore, Erlang.erlang.«is_function/2», Lynx.Except.guard, closure]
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
  simp only [closure, Term.true] at hm
  rw [hm]
  by_cases hg : ∃ rs s2, c = .tuple #[.tuple #[.atom "ok", rs], s2]
  · obtain ⟨rs, s2, rfl⟩ := hg
    simp [fromCore, Lynx.Except.tryWith_ok, hc]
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
  simp [«map_means:ensures/5», elixir_core d xs x body env s hp henv, hc, bind, Except.bind]

end ClosuresLaws
