module

public import Elixir.Burnish.ReversedLawsTest
public import Erlang.program

@[expose] public section

/-!
`Burnish.Fusion` writes a list `Enum.reduce/3` conses up from `[]` and
`Enum.reverse/1` turns around as `Enum.map/2`, or as a `for` with a
filter where the step skips an element. On a proper list each side runs
the step's parts on each element in turn and returns what was consed in
order (`run`), from `Enum`'s own code; a `for` compiles to the same
`reduce` followed by `:lists.reverse/1`. The closures stand for the
step's condition and the expressions it conses, which the rewrite moves
unchanged into the new function or comprehension. Each side calls them
one level deeper in the dispatcher than the law, so the equations are
stated for functions whose calls stop depending on the depth past some
`k`, at any depth past `k`.
-/

namespace ReversedLaws

open Lynx
open Elixir.Burnish.ReversedLawsTest

abbrev D (n : Nat) := Dispatcher.ofTable Erlang.program.fun_table n

/-- Each element's step in turn: what it conses, or `none` where it
skips the element, stopping at the first that raises. -/
def run (P : Term → Except Exception (Option Term)) : List Term → Except Exception (List Term)
  | [] => pure []
  | x :: rest => do
    let o ← P x
    let ys ← run P rest
    pure (match o with | some y => y :: ys | none => ys)

/-- What a step does with the accumulator. -/
abbrev Stepped (P : Term → Except Exception (Option Term)) (x acc : Term) : Except Exception Term :=
  P x >>= fun o => pure (match o with | some y => Term.cons y acc | none => acc)

theorem foldl_run (d : Dispatcher) (fn : Term) (P : Term → Except Exception (Option Term))
    (hf : Erlang.erlang.«is_function/2» fn (.integer 2) = .ok Term.true)
    (hs : ∀ x acc, d.pure fn #[x, acc] = Stepped P x acc) (l : List Term) :
    ∀ zs : List Term, Elixir.Enum.«-reduce/3-lists^foldl/2-/3» d (Term.list l) (Term.list zs) fn =
      (run P l >>= fun ys => pure (Term.list (ys.reverse ++ zs))) := by
  induction l with
  | nil =>
    intro zs
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    simp [Term.list, run, hf, Term.true]
  | cons x rest ih =>
    intro zs
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    simp only [Term.list, hs, Stepped, run]
    cases P x with
    | error e => rfl
    | ok o =>
      cases o with
      | some y =>
        have := ih (y :: zs)
        simp only [Term.list] at this
        simp only [bind, Except.bind, pure, Except.pure] at this ⊢
        rw [this]
        cases run P rest <;> simp
      | none =>
        have := ih zs
        simp only [bind, Except.bind, pure, Except.pure] at this ⊢
        rw [this]
        cases run P rest <;> rfl

theorem reduce_list (d : Dispatcher) (l : List Term) (acc fn : Term) :
    Elixir.Enum.«reduce/3» d (Term.list l) acc fn = Elixir.Enum.«-reduce/3-lists^foldl/2-/3» d (Term.list l) acc fn := by
  unfold Elixir.Enum.«reduce/3»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem foldl_cons_list (ys zs : List Term) :
    ys.foldl (fun a y => Term.cons y a) (Term.list zs) = Term.list (ys.reverse ++ zs) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]; exact ih (y :: zs)

theorem reverse1_list (l : List Term) : Erlang.lists.«reverse/1» (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    simp only [Term.list, Erlang.lists.«reverse/1»]
    have := Erlang.lists.«reverse/2_list» (c :: rest) (Term.list [b, a])
    simp only [Term.list] at this
    rw [this, foldl_cons_list (c :: rest) [b, a]]
    simp

theorem enum_reverse_list (d : Dispatcher) (l : List Term) :
    Elixir.Enum.«reverse/1» d (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    simp only [Term.list, Elixir.Enum.«reverse/1»]
    have := Erlang.lists.«reverse/2_list» (c :: rest) (Term.list [b, a])
    simp only [Term.list] at this
    rw [this, foldl_cons_list (c :: rest) [b, a]]
    simp

theorem lmap_list (d : Dispatcher) (f : Term) (G : Term → Except Exception Term)
    (hG : ∀ x, d.pure f #[x] = G x)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) (l : List Term) :
    Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f = (l.mapM G >>= fun ys => pure (Term.list ys)) := by
  induction l with
  | nil =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp [Term.list, hf, Term.true]
  | cons x rest ih =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp only [List.mapM_cons, hG] at ih ⊢
    rw [ih]
    cases G x with
    | error e => rfl
    | ok y => cases List.mapM G rest <;> rfl

theorem map2_list (d : Dispatcher) (l : List Term) (f : Term) :
    Elixir.Enum.«map/2» d (Term.list l) f = Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f := by
  unfold Elixir.Enum.«map/2»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem run_some (G : Term → Except Exception Term) (l : List Term) :
    run (fun x => G x >>= fun y => pure (some y)) l = l.mapM G := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [run, List.mapM_cons, ih]
    cases G x with
    | error e => rfl
    | ok y => cases List.mapM G rest <;> rfl

/-- The reduce side: the step's run, in order. -/
theorem reduced (n : Nat) (fn : Term) (P : Term → Except Exception (Option Term))
    (hf : Erlang.erlang.«is_function/2» fn (.integer 2) = .ok Term.true)
    (hs : ∀ x acc, (D n).pure fn #[x, acc] = Stepped P x acc) (l : List Term) :
    (Elixir.Enum.«reduce/3» (D n) (Term.list l) .nil fn >>= Elixir.Enum.«reverse/1» (D n)) =
      (run P l >>= fun ys => pure (Term.list ys)) := by
  rw [reduce_list, show (Term.nil : Term) = Term.list [] from rfl, foldl_run _ _ P hf hs l []]
  cases run P l <;> simp [bind, Except.bind, enum_reverse_list]

/-- The comprehension side: the same, turned around by `:lists.reverse/1`. -/
theorem comprehended_run (n : Nat) (fn : Term) (P : Term → Except Exception (Option Term))
    (hf : Erlang.erlang.«is_function/2» fn (.integer 2) = .ok Term.true)
    (hs : ∀ x acc, (D n).pure fn #[x, acc] = Stepped P x acc) (l : List Term) :
    (Elixir.Enum.«reduce/3» (D n) (Term.list l) .nil fn >>= Erlang.lists.«reverse/1») =
      (run P l >>= fun ys => pure (Term.list ys)) := by
  rw [reduce_list, show (Term.nil : Term) = Term.list [] from rfl, foldl_run _ _ P hf hs l []]
  cases run P l <;> simp [bind, Except.bind, reverse1_list]

/-- `if` on a value, as the translated code picks its branch: `falsy`
on `false` and `nil`, `truthy` on anything else. -/
def pick {α : Type} (v : Term) (falsy truthy : α) : α :=
  match Term.isMember v [.atom "false", .atom "nil"] with
  | .atom "true" => falsy
  | _ => truthy

/-- Both sides of a goal that branch on the same `if`, taken one value
of the condition at a time. -/
local macro "picked" : tactic => `(tactic| (
  generalize Term.isMember _ [Term.atom "false", Term.atom "nil"] = t
  cases t
  all_goals first
    | rfl
    | (rename_i s; by_cases hs : s = "true" <;> simp [hs])))

/-- Consing what `f` returns and reversing is mapping `f`, whatever `f`
is: both sides call it at the same depth. -/
theorem reversed_map (m : Nat) (l : List Term) (f : Term) :
    «consed/2» (D (m + 1)) (Term.list l) f = «mapped/2» (D (m + 1)) (Term.list l) f := by
  unfold «consed/2» «mapped/2»
  simp only [pure_bind]
  let G := fun x => (D m).pure f #[x]
  rw [reduced (m + 1) _ (fun x => G x >>= fun y => pure (some y)) rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-consed/2-fun-0-/2».pure]
      simp only [«-consed/2-fun-0-/3», Stepped, G]
      cases (D m).pure f #[x] <;> rfl)]
  rw [map2_list, lmap_list _ _ G (fun x => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-mapped/2-fun-0-/1».pure]
      rfl) rfl, run_some]

/-- Consing one of two values by a condition and reversing is mapping
the `if` that picks the value. -/
theorem reversed_if (m : Nat) (l : List Term) (c a b : Term) :
    «consed_if/4» (D (m + 1)) (Term.list l) c a b = «mapped_if/4» (D (m + 1)) (Term.list l) c a b := by
  unfold «consed_if/4» «mapped_if/4»
  simp only [pure_bind]
  let G := fun x => (D m).pure c #[x] >>= fun cv => pick cv ((D m).pure b #[x]) ((D m).pure a #[x])
  rw [reduced (m + 1) _ (fun x => G x >>= fun y => pure (some y)) rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-consed_if/4-fun-0-/2».pure]
      simp only [«-consed_if/4-fun-0-/5», Stepped, G]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        cases (D m).pure a #[x] <;> cases (D m).pure b #[x] <;>
          simp only [bind, Except.bind, Lynx.Except.guard_ok, pick] <;> picked)]
  rw [map2_list, lmap_list _ _ G (fun x => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-mapped_if/4-fun-0-/1».pure]
      simp only [«-mapped_if/4-fun-0-/4», G]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        simp only [bind, Except.bind, Lynx.Except.guard_ok, pick]
        picked) rfl, run_some]

/-- Consing a value where a condition holds and reversing is the `for`
that filters on the condition. -/
theorem reversed_keep (m : Nat) (l : List Term) (c f : Term) :
    «kept/3» (D (m + 1)) (Term.list l) c f = «comprehended/3» (D (m + 1)) (Term.list l) c f := by
  unfold «kept/3» «comprehended/3»
  simp only [pure_bind]
  let P := fun x => (D m).pure c #[x] >>= fun cv =>
    pick cv (pure none) ((D m).pure f #[x] >>= fun y => pure (some y))
  rw [reduced (m + 1) _ P rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-kept/3-fun-0-/2».pure]
      simp only [«-kept/3-fun-0-/4», Stepped, P]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        cases (D m).pure f #[x] <;>
          simp only [bind, Except.bind, Lynx.Except.guard_ok, pick] <;> picked)]
  rw [comprehended_run (m + 1) _ P rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-comprehended/3-fun-0-/2».pure]
      simp only [«-comprehended/3-fun-0-/4», Stepped, P]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        cases (D m).pure f #[x] <;>
          simp only [bind, Except.bind, Lynx.Except.guard_ok, pick] <;> picked)]

/-- Consing a value where a condition fails and reversing is the `for`
that filters on the negated condition. -/
theorem reversed_drop (m : Nat) (l : List Term) (c f : Term) :
    «dropped/3» (D (m + 1)) (Term.list l) c f = «comprehended_not/3» (D (m + 1)) (Term.list l) c f := by
  unfold «dropped/3» «comprehended_not/3»
  simp only [pure_bind]
  let P := fun x => (D m).pure c #[x] >>= fun cv =>
    pick cv ((D m).pure f #[x] >>= fun y => pure (some y)) (pure none)
  rw [reduced (m + 1) _ P rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-dropped/3-fun-0-/2».pure]
      simp only [«-dropped/3-fun-0-/4», Stepped, P]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        cases (D m).pure f #[x] <;>
          simp only [bind, Except.bind, Lynx.Except.guard_ok, pick] <;> picked)]
  rw [comprehended_run (m + 1) _ P rfl
    (fun x acc => by
      rw [Erlang.program.«Elixir.Burnish.ReversedLawsTest:-comprehended_not/3-fun-0-/2».pure]
      simp only [«-comprehended_not/3-fun-0-/4», Stepped, P]
      cases (D m).pure c #[x] with
      | error e => rfl
      | ok cv =>
        cases (D m).pure f #[x] <;>
          simp only [bind, Except.bind, Lynx.Except.guard_ok, pick] <;> picked)]

end ReversedLaws
