module

public import Elixir.Burnish.Core
public import Terms

@[expose] public section

/-!
What Elixir's pattern matching means, and that `Core.match/3` is it.

A law can hold a real Elixir pattern, but only a fixed one: no law can
range over patterns, which are syntax and not values. What a law's
pattern means comes from Lynx, which translates an Elixir pattern into a
Lean pattern one constructor at a time (`term` in Lynx's
`Runner/Terms.lean`, with `pattern := true`):

* a variable becomes a Lean variable, which binds whatever is there;
* `_` becomes Lean's `_`, which matches anything and binds nothing;
* an atom, a number or a string becomes its constructor applied to its
  value, which matches only that same term (`1` is not `1.0`);
* `[h | t]` becomes `Term.cons` of the translated head and tail;
* `{p1, ..., pn}` becomes `Term.tuple` of the `n` translated elements.

`elixirMatch` states that over the core's patterns (`{:pvar, n}`,
`{:pwild}`, `{:plit, l}`, `{:pcons, h, t}` and `{:ptuple, ps}`, `ps`
being the elements as a list pattern ending in `{:plit, []}`), with a
variable bound into the environment's entries as `Map.put/3` binds it.
`match_spec` proves that `Core.match/3` gives what it gives, for every
pattern, by induction on the pattern. The laws in
`test/laws/matching_test.exs` hold each constructor as a real Elixir
pattern against it, so Lynx's translation, not a reading of it, is
what each clause answers to.
-/

namespace Patterns

open Lynx Elixir.Burnish.Core

open Classical

mutual

/-- Patterns as `Lower` builds them: every literal canonical, and a
tuple pattern's elements a proper list of patterns, as an Elixir tuple
pattern has a fixed size. -/
inductive Pat : Term → Prop where
  | var (n : Term) : Pat (.tuple ⟨[.atom "pvar", n]⟩)
  | wild : Pat (.tuple ⟨[.atom "pwild"]⟩)
  | lit (l : Term) : Term.Canonical l → Pat (.tuple ⟨[.atom "plit", l]⟩)
  | cons (h t : Term) : Pat h → Pat t → Pat (.tuple ⟨[.atom "pcons", h, t]⟩)
  | tuple (ps : Term) : Elems ps → Pat (.tuple ⟨[.atom "ptuple", ps]⟩)

inductive Elems : Term → Prop where
  | nil : Elems (.tuple ⟨[.atom "plit", .nil]⟩)
  | cons (p rest : Term) : Pat p → Elems rest → Elems (.tuple ⟨[.atom "pcons", p, rest]⟩)

end

mutual

/-- The environment's entries after Elixir's match of the pattern
against `v`, or `none` where it does not match. -/
noncomputable def elixirMatch :
    Term → Term → List (Term × Term) → Option (List (Term × Term))
  | .tuple ⟨[.atom "pvar", n]⟩, v, env => some (Term.mapPut n v env)
  | .tuple ⟨[.atom "pwild"]⟩, _, env => some env
  | .tuple ⟨[.atom "plit", l]⟩, v, env => if v = l then some env else none
  | .tuple ⟨[.atom "pcons", ph, pt]⟩, .cons h t, env =>
    (elixirMatch ph h env).bind fun env => elixirMatch pt t env
  | .tuple ⟨[.atom "ptuple", ps]⟩, .tuple es, env => elixirElems ps es.toList env
  | _, _, _ => none

/-- A tuple's elements against the patterns for them, in order, all of
them and no more. -/
noncomputable def elixirElems :
    Term → List Term → List (Term × Term) → Option (List (Term × Term))
  | .tuple ⟨[.atom "pcons", p, rest]⟩, e :: es, env =>
    (elixirMatch p e env).bind fun env => elixirElems rest es env
  | .tuple ⟨[.atom "plit", .nil]⟩, [], env => some env
  | _, _, _ => none

end

/-- What `Core.match/3` returns for a match's outcome. -/
def result : Option (List (Term × Term)) → Term
  | some env => .tuple #[.atom "ok", .map env]
  | none => .atom "error"

/-- Exactly equal canonical terms are the same term, and every term is
exactly equal to itself. -/
theorem exact_canonical {v l : Term} (hv : Term.Canonical v) (hl : Term.Canonical l) :
    Erlang.erlang.«=:=/2» v l = .ok (if v = l then .atom "true" else .atom "false") := by
  unfold Erlang.erlang.«=:=/2»
  by_cases h : v = l
  · subst h
    simp [Term.true]
  · have differ : ¬Term.compareExact (Term.fuel v l) v l = .eq :=
      fun c => h (Term.eq_of_canonical hv hl c)
    simp [h, differ, Term.false]

mutual

/-- `Core.match/3` matches as Elixir does, for every pattern. -/
theorem match_spec : ∀ {p : Term}, Pat p → ∀ (v : Term) (env : List (Term × Term)),
    Term.Canonical v → «match/3» p v (.map env) = .ok (result (elixirMatch p v env))
  | _, .var n, v, env, _ => by
    rw [«match/3».eq_def]
    simp [Erlang.maps.«put/3», elixirMatch, result, pure, Except.pure]
  | _, .wild, v, env, _ => by
    rw [«match/3».eq_def]
    simp [elixirMatch, result, pure, Except.pure]
  | _, .lit l hl, v, env, hv => by
    rw [«match/3».eq_def]
    simp only [exact_canonical hv hl]
    by_cases h : v = l <;> simp [h, elixirMatch, result, pure, Except.pure]
  | _, .cons h t ph pt, v, env, hv => by
    rw [«match/3».eq_def]
    cases hv with
    | cons vh vt hvh hvt =>
      simp only [match_spec ph vh env hvh, bind, Except.bind]
      cases e : elixirMatch h vh env with
      | none => simp [e, result, elixirMatch, pure, Except.pure]
      | some env' =>
        simp only [result]
        rw [match_spec pt vt env' hvt]
        simp [e, elixirMatch] <;> rfl
    | _ => simp [elixirMatch, result, pure, Except.pure]
  | _, .tuple ps hps, v, env, hv => by
    rw [«match/3».eq_def]
    cases hv with
    | tuple es hes =>
      simp only [Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_to_list/1», bind, Except.bind]
      simp only [Term.true]
      rw [elems_spec hps es.toList env (fun e m => hes e (Array.mem_toList_iff.mp m))]
      simp [elixirMatch]
    | _ => simp [Erlang.erlang.«is_tuple/1», elixirMatch, result, pure, Except.pure, Term.false]

/-- A tuple's elements, as a list, against its element patterns. -/
theorem elems_spec : ∀ {ps : Term}, Elems ps → ∀ (es : List Term) (env : List (Term × Term)),
    (∀ e ∈ es, Term.Canonical e) →
      «match/3» ps (Term.list es) (.map env) = .ok (result (elixirElems ps es env))
  | _, .nil, es, env, hes => by
    rw [«match/3».eq_def]
    cases es with
    | nil => simp [Erlang.erlang.«=:=/2», elixirElems, result, pure, Except.pure, Term.true]
    | cons e es =>
      simp [Erlang.erlang.«=:=/2», elixirElems, result, pure, Except.pure, Term.false]
  | _, .cons p rest hp hrest, es, env, hes => by
    rw [«match/3».eq_def]
    cases es with
    | nil => simp [elixirElems, result, pure, Except.pure]
    | cons e es =>
      simp only [Term.list, match_spec hp e env (hes e (List.mem_cons_self ..)), bind, Except.bind]
      cases m : elixirMatch p e env with
      | none => simp [m, result, elixirElems, pure, Except.pure]
      | some env' =>
        simp only [result]
        rw [elems_spec hrest es env' (fun x hx => hes x (List.mem_cons_of_mem _ hx))]
        simp [m, elixirElems] <;> rfl

end

end Patterns
