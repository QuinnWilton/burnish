module

public import Lynx
public import Lynx.Modules.Erlang.lists

@[expose] public section

/-!
Facts about lists, maps' entries and `:lists`, which mention nothing a
group translates, shared by the groups that reason about `Enum` and
`Map` over lists: a fold that conses reverses, `:lists.reverse/2` onto a
cell gives a cell, and the pairs a map's entries give. `:lists.reverse/1`
is not here: each group translates it from Erlang's source.
-/

namespace Lists

open Lynx

/-- A list cell or the empty list, what `is_list/1` accepts. -/
def IsCell : Term → Prop
  | .nil => True
  | .cons _ _ => True
  | _ => False

theorem reverse2_cons (l a b : Term) : ∀ r, Erlang.lists.«reverse/2» l (.cons a b) = .ok r → ∃ c e, r = .cons c e := by
  induction l generalizing a b with
  | nil => intro r h; simp [Erlang.lists.«reverse/2»] at h; exact ⟨_, _, h.symm⟩
  | cons x rest _ ih => intro r h; rw [Erlang.lists.«reverse/2»] at h; exact ih _ _ r h
  | _ => intro r h; simp [Erlang.lists.«reverse/2»] at h

theorem foldlM_cons {α : Type} (g : α → Except Exception Term) (ps : List α) : ∀ acc : Term,
    ps.foldlM (fun acc p => g p >>= fun y => pure (Term.cons y acc)) acc =
      (ps.mapM g >>= fun ys => pure (ys.foldl (fun a y => Term.cons y a) acc)) := by
  induction ps with
  | nil => intro acc; rfl
  | cons p rest ih =>
    intro acc
    simp only [List.foldlM_cons, List.mapM_cons]
    cases g p with
    | error e => rfl
    | ok y =>
      simp only [bind, Except.bind, pure, Except.pure] at ih ⊢
      rw [ih]
      cases List.mapM g rest <;> rfl

theorem mapM_head (g : Term → Option Term) (k : Term) (ks : List Term) (v : Term) (vs : List Term)
    (h : ((k :: ks).mapM g).getD [] = v :: vs) : (([k] : List Term).mapM g).getD [] = [v] := by
  simp only [List.mapM_cons, List.mapM_nil] at *
  cases hk : g k with
  | none => simp [hk] at h
  | some w =>
    cases hr : ks.mapM g with
    | none => simp [hk, hr] at h
    | some ws => simp_all [Option.bind]

theorem keys_head (k : Term) (ks : List Term) (m : Term) (v : Term) (vs : List Term)
    (h : Term.getMapKeys (k :: ks) m = v :: vs) : Term.getMapKeys [k] m = [v] := by
  cases m
  all_goals simp only [Term.getMapKeys] at h ⊢
  all_goals first | exact mapM_head _ _ _ _ _ h | simp at h

/-- Each binding of the map in turn, as a `{key, value}` pair. -/
abbrev pairs (es : List (Term × Term)) : List Term := (Term.mapEntries es).map fun e => .tuple #[e.1, e.2]

theorem mapM_pairs (G : Term → Except Exception Term) (es : List (Term × Term)) :
    (pairs es).mapM G = (Term.mapEntries es).mapM fun e => G (.tuple #[e.1, e.2]) := by
  unfold pairs
  generalize Term.mapEntries es = l
  induction l with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, List.mapM_cons, ih]

theorem foldl_cons_list (ys zs : List Term) :
    ys.foldl (fun a y => Term.cons y a) (Term.list zs) = Term.list (ys.reverse ++ zs) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]; exact ih (y :: zs)

theorem found_some {e : List (Term × Term)} {key v : Term} (h : Term.mapLookup e key = some v) :
    (e.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).isSome = true := by
  unfold Term.mapLookup at h
  cases hf : e.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1) with
  | none => rw [hf] at h; cases h
  | some p => rfl

end Lists
