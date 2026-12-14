module

public import Elixir.Burnish.MatchingLawsTest
public import Patterns

@[expose] public section

/-!
Each law holds a real Elixir pattern, as Lynx translates it, against
`Core.match/3` on the core pattern for it. Every proof first rewrites
`Core.match/3` into `elixirMatch` with `match_spec`, so what each law
checks is that clause of `elixirMatch` against Lynx's translation of
the pattern: a law fails if the two disagree on any value.
-/

namespace MatchingLaws

-- Simp lists name what some cases of a split need and others do not.
set_option linter.unusedSimpArgs false

open Lynx
open Elixir.Burnish.MatchingLawsTest
open Patterns

/-- A map, as `is_map/1` accepts it, is a map of some entries. -/
theorem map_of {env : Term} (h : Erlang.erlang.«is_map/1» env = .ok Term.true) :
    ∃ entries, env = .map entries := by
  cases env <;> simp_all [Erlang.erlang.«is_map/1», Term.true, Term.false]

/-- Every term is exactly equal to itself. -/
theorem exact_self (t : Term) : Erlang.erlang.«=:=/2» t t = .ok Term.true := by
  simp [Erlang.erlang.«=:=/2», Term.true]

theorem var_matches (v env : Term) (hv : Term.Canonical v)
    (requires : «var_matches:requires/2» v env = .ok Term.true) :
    «var_matches:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  have core := match_spec (.var (.atom "x")) v entries hv
  simp only [elixirMatch, result] at core
  simp only [«var_matches:ensures/2», «var_case/2», Erlang.maps.«put/3», core, bind, Except.bind,
    pure, Except.pure, exact_self]

theorem wild_matches (v env : Term) (hv : Term.Canonical v)
    (requires : «wild_matches:requires/2» v env = .ok Term.true) :
    «wild_matches:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  simp only [«wild_matches:ensures/2», «wild_case/2», match_spec .wild v entries hv, bind,
    Except.bind, pure, Except.pure, elixirMatch, result, exact_self]

theorem pinned_matches (v l env : Term) (hv : Term.Canonical v) (hl : Term.Canonical l)
    (requires : «pinned_matches:requires/3» v l env = .ok Term.true) :
    «pinned_matches:ensures/3» v l env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  have core := match_spec (.lit l hl) v entries hv
  simp only [elixirMatch, result] at core
  simp only [«pinned_matches:ensures/3», «pinned_case/3», core, Lynx.Except.guard,
    exact_canonical hv hl, bind, Except.bind]
  by_cases h : v = l <;> simp [h, pure, Except.pure]

theorem literals_match (v env : Term) (hv : Term.Canonical v)
    (requires : «literals_match:requires/2» v env = .ok Term.true) :
    «literals_match:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  simp only [«literals_match:ensures/2», «literal_cases/2», «literal_matches/2»,
    match_spec (.lit _ (.atom "a")) v entries hv, match_spec (.lit _ (.integer 1)) v entries hv,
    match_spec (.lit _ .nil) v entries hv,
    match_spec (.lit _ (.bitstring _ _ (Term.Bitstring.valid_aligned _))) v entries hv]
  cases v with
  | atom s =>
    by_cases h : s = "a"
    · subst h; simp [elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
    · simp [h, elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
  | integer n =>
    by_cases h : n = 1
    · subst h; simp [elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
    · simp [h, elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
  | bitstring bytes bits valid =>
    by_cases h : bytes = ⟨#[97]⟩ ∧ bits = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
    · simp [h, elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]
      done
  | _ => simp [elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]

theorem cons_matches (v env : Term) (hv : Term.Canonical v)
    (requires : «cons_matches:requires/2» v env = .ok Term.true) :
    «cons_matches:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  simp only [«cons_matches:ensures/2», match_spec (.cons _ _ (.var (.atom "h")) (.var (.atom "t"))) v entries hv]
  cases v <;> simp [«cons_case/2», elixirMatch, result, Erlang.maps.«put/3», exact_self, pure, Except.pure, bind, Except.bind]
  all_goals done

theorem tuples_match (v env : Term) (hv : Term.Canonical v)
    (requires : «tuples_match:requires/2» v env = .ok Term.true) :
    «tuples_match:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  simp only [«tuples_match:ensures/2», «tuple_matches/2», «elems/1», Term.list, pure, Except.pure,
    bind, Except.bind,
    match_spec (.tuple _ .nil) v entries hv,
    match_spec (.tuple _ (.cons _ _ (.var (.atom "x")) .nil)) v entries hv,
    match_spec (.tuple _ (.cons _ _ (.var (.atom "x")) (.cons _ _ (.var (.atom "y")) .nil))) v entries hv,
    match_spec (.tuple _ (.cons _ _ (.var (.atom "x")) (.cons _ _ (.var (.atom "y"))
      (.cons _ _ (.var (.atom "z")) .nil)))) v entries hv]
  cases v with
  | tuple es =>
    rcases es with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩⟩ <;>
      simp [«tuple_cases/2», elixirMatch, elixirElems, result, Erlang.maps.«put/3», exact_self,
        pure, Except.pure, bind, Except.bind]
  | _ =>
    simp [«tuple_cases/2», elixirMatch, result, exact_self, pure, Except.pure, bind, Except.bind]

theorem nested_matches (v env : Term) (hv : Term.Canonical v)
    (requires : «nested_matches:requires/2» v env = .ok Term.true) :
    «nested_matches:ensures/2» v env = .ok Term.true := by
  obtain ⟨entries, rfl⟩ := map_of requires
  simp only [«nested_matches:ensures/2», «nested_pattern/0», pure, Except.pure, bind, Except.bind,
    match_spec (.tuple _ (.cons _ _ (.lit (.atom "ok") (.atom _))
      (.cons _ _ (.cons _ _ (.var (.atom "h")) .wild) .nil))) v entries hv]
  -- The tuple's elements, as `elixirElems` takes them.
  have go : ∀ es : List Term, «nested_case/2» (.tuple ⟨es⟩) (.map entries) =
      .ok (result (elixirElems (.tuple ⟨[.atom "pcons", .tuple ⟨[.atom "plit", .atom "ok"]⟩,
        .tuple ⟨[.atom "pcons", .tuple ⟨[.atom "pcons", .tuple ⟨[.atom "pvar", .atom "h"]⟩,
          .tuple ⟨[.atom "pwild"]⟩]⟩, .tuple ⟨[.atom "plit", .nil]⟩]⟩]⟩) es entries)) := by
    intro es
    rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
      simp [«nested_case/2», elixirMatch, elixirElems, result, pure, Except.pure]
    by_cases h : a = .atom "ok"
    · subst h
      cases b <;> simp [elixirMatch, elixirElems, result, Erlang.maps.«put/3»]
    · cases a <;> simp_all [elixirMatch, elixirElems, result]
  cases v with
  | tuple es =>
    rcases es with ⟨es⟩
    simp [go, exact_self, elixirMatch]
  | _ => simp [«nested_case/2», elixirMatch, result, exact_self, pure, Except.pure]

end MatchingLaws
