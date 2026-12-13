module

public import Elixir.Burnish.GroupedLawsTest
public import Erlang.program

@[expose] public section

/-!
Under `:raises`, `Burnish.Fusion` writes a list `Enum.reduce/3` that
appends each pair's value to its key's list with `Map.update/4` as
`Enum.group_by/3`, which reverses the list and prepends. On a proper
list of pairs, each step of either keeps a map whose lookup of any key
is the list of that key's values in order (`Holds`), so the two maps
are equal by `===`, though they bind their keys in different orders. A
list holding anything else makes both raise, as either side's step
raises on it whatever the map so far.
-/

namespace GroupedLaws

open Lynx
open Elixir.Burnish.GroupedLawsTest

abbrev D (n : Nat) := Dispatcher.ofTable Erlang.program.fun_table n

/-- Whenever either returns a value, the other returns one equal by `===`. -/
def Related (a b : Except Exception Term) : Prop :=
  (∀ v, a = .ok v → ∃ w, b = .ok w ∧ Term.compareExact (Term.fuel v w) v w = .eq) ∧
  (∀ w, b = .ok w → ∃ v, a = .ok v ∧ Term.compareExact (Term.fuel v w) v w = .eq)

def pair (p : Term × Term) : Term := .tuple ⟨[p.1, p.2]⟩

def IsPair (x : Term) : Prop := ∃ k v, x = pair (k, v)

/-- The values of the pairs whose key is `q`, in order. -/
def vals (ps : List (Term × Term)) (q : Term) : List Term :=
  (ps.filter (fun p => decide (Term.compareExact (Term.fuel q p.1) q p.1 = .eq))).map Prod.snd

def look (ps : List (Term × Term)) (q : Term) : Option Term :=
  if vals ps q = [] then none else some (Term.list (vals ps q))

/-- A map whose every lookup is the list of that key's values. -/
def Holds (ps : List (Term × Term)) (acc : Term) : Prop :=
  ∃ e, acc = .map e ∧ ∀ q, Term.mapLookup e q = look ps q

/-- Each element's step in turn. -/
def steps (S : Term → Term → Except Exception Term) : List Term → Term → Except Exception Term
  | [], acc => pure acc
  | x :: rest, acc => S x acc >>= steps S rest

theorem steps_append (S : Term → Term → Except Exception Term) (xs ys : List Term) :
    ∀ acc, steps S (xs ++ ys) acc = (steps S xs acc >>= steps S ys) := by
  induction xs with
  | nil => intro acc; rfl
  | cons x rest ih =>
    intro acc
    simp only [List.cons_append, steps, bind_assoc]
    cases S x acc with
    | error e => rfl
    | ok a => exact ih a

/-- A list holding an element whose step always raises never returns. -/
theorem steps_fails (S : Term → Term → Except Exception Term) (y : Term)
    (hy : ∀ acc r, S y acc ≠ .ok r) (xs : List Term) (hm : y ∈ xs) :
    ∀ acc r, steps S xs acc ≠ .ok r := by
  induction xs with
  | nil => cases hm
  | cons z rest ih =>
    intro acc r
    simp only [steps]
    cases hz : S z acc with
    | error e => simp [bind, Except.bind]
    | ok a =>
      simp only [bind, Except.bind]
      cases List.mem_cons.mp hm with
      | inl h => subst h; exact absurd hz (hy acc a)
      | inr h => exact ih h a r

theorem vals_congr (ps : List (Term × Term)) {q k : Term}
    (h : Term.compareExact (Term.fuel q k) q k = .eq) : vals ps q = vals ps k := by
  unfold vals
  congr 1
  apply List.filter_congr
  intro p _
  rw [Term.compareExact_congr_left h]

theorem vals_snoc (ps : List (Term × Term)) (k v q : Term) :
    vals (ps ++ [(k, v)]) q =
      vals ps q ++ (if Term.compareExact (Term.fuel q k) q k = .eq then [v] else []) := by
  unfold vals
  by_cases h : Term.compareExact (Term.fuel q k) q k = .eq <;> simp [List.filter_append, h]

theorem vals_cons (ps : List (Term × Term)) (k v q : Term) :
    vals ((k, v) :: ps) q =
      (if Term.compareExact (Term.fuel q k) q k = .eq then v :: vals ps q else vals ps q) := by
  unfold vals
  by_cases h : Term.compareExact (Term.fuel q k) q k = .eq <;> simp [List.filter_cons, h]

theorem holds_nil : Holds [] (.map []) :=
  ⟨[], rfl, fun q => by simp [Term.mapLookup, look, vals]⟩

theorem found_some {e : List (Term × Term)} {key v : Term} (h : Term.mapLookup e key = some v) :
    (e.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).isSome = true := by
  unfold Term.mapLookup at h
  cases hf : e.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1) with
  | none => rw [hf] at h; cases h
  | some p => rfl

theorem found_exists {e : List (Term × Term)} {key v : Term} (h : Term.mapLookup e key = some v) :
    ∃ a, (∃ x, (a, x) ∈ e) ∧ Term.compareExact (Term.fuel key a) key a = .eq := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (found_some h)
  exact ⟨p.1, ⟨p.2, List.mem_of_find?_eq_some hp⟩, by simpa [Term.equalExact_eq_decide] using List.find?_some hp⟩

/-- Binding `k` to `k`'s values in `qs` keeps the map holding them. -/
theorem holds_put (ps qs : List (Term × Term)) (e : List (Term × Term)) (k : Term)
    (he : ∀ q, Term.mapLookup e q = look ps q)
    (hk : vals qs k ≠ [])
    (hsame : ∀ q, Term.compareExact (Term.fuel q k) q k = .eq → vals qs q = vals qs k)
    (hother : ∀ q, Term.compareExact (Term.fuel q k) q k ≠ .eq → vals qs q = vals ps q) :
    Holds qs (.map (Term.mapPut k (Term.list (vals qs k)) e)) := by
  refine ⟨_, rfl, fun q => ?_⟩
  rw [Term.mapLookup_mapPut]
  by_cases hq : Term.compareExact (Term.fuel q k) q k = .eq
  · simp [hq, look, hsame q hq, hk]
  · simp only [hq, if_false, he q, look, hother q hq]

theorem append_step (m : Nat) (ps : List (Term × Term)) (k v acc : Term) (h : Holds ps acc) :
    ∃ acc', «-appended/1-fun-1-/2» (D m) (pair (k, v)) acc = .ok acc' ∧ Holds (ps ++ [(k, v)]) acc' := by
  obtain ⟨e, rfl, he⟩ := h
  have hk : vals (ps ++ [(k, v)]) k ≠ [] := by simp [vals_snoc]
  have hsame : ∀ q, Term.compareExact (Term.fuel q k) q k = .eq →
      vals (ps ++ [(k, v)]) q = vals (ps ++ [(k, v)]) k := fun q hq => vals_congr _ hq
  have hother : ∀ q, Term.compareExact (Term.fuel q k) q k ≠ .eq →
      vals (ps ++ [(k, v)]) q = vals ps q := fun q hq => by simp [vals_snoc, hq]
  refine ⟨_, ?_, holds_put ps _ e k he hk hsame hother⟩
  unfold «-appended/1-fun-1-/2» pair Elixir.Map.«update/4»
  simp only [Term.getMapKeys_single, he k, pure_bind]
  cases hv : vals ps k with
  | nil =>
    simp [look, hv, vals_snoc, Erlang.erlang.«is_function/2», Term.true, Erlang.maps.«put/3»]
  | cons a as =>
    have hl : Term.mapLookup e k = some (Term.list (a :: as)) := by rw [he k]; simp [look, hv]
    simp [look, hv, vals_snoc, Erlang.erlang.«is_function/2», Term.true, Erlang.erlang.«is_map/1»,
      Erlang.maps.«update/3», found_exists hl, Erlang.erlang.«++/2_lists»,
      Erlang.program.«Elixir.Burnish.GroupedLawsTest:-appended/1-fun-0-/1».pure, «-appended/1-fun-0-/2»]
    rw [Erlang.erlang.«++/2_lists»]
    rfl

abbrev keyFun : Term := .function false "Elixir.Burnish.GroupedLawsTest" "-grouped/1-fun-1-" 1 #[]
abbrev valueFun : Term := .function false "Elixir.Burnish.GroupedLawsTest" "-grouped/1-fun-0-" 1 #[]

theorem group_step (m : Nat) (ps : List (Term × Term)) (k v acc : Term) (h : Holds ps acc) :
    ∃ acc', Elixir.Enum.«-group_by/3-fun-0-/4» (D m) keyFun valueFun (pair (k, v)) acc = .ok acc' ∧
      Holds ((k, v) :: ps) acc' := by
  obtain ⟨e, rfl, he⟩ := h
  have hk : vals ((k, v) :: ps) k ≠ [] := by simp [vals_cons]
  have hsame : ∀ q, Term.compareExact (Term.fuel q k) q k = .eq →
      vals ((k, v) :: ps) q = vals ((k, v) :: ps) k := fun q hq => vals_congr _ hq
  have hother : ∀ q, Term.compareExact (Term.fuel q k) q k ≠ .eq →
      vals ((k, v) :: ps) q = vals ps q := fun q hq => by simp [vals_cons, hq]
  refine ⟨_, ?_, holds_put ps _ e k he hk hsame hother⟩
  unfold Elixir.Enum.«-group_by/3-fun-0-/4»
  simp only [Erlang.program.«Elixir.Burnish.GroupedLawsTest:-grouped/1-fun-1-/1».pure,
    Erlang.program.«Elixir.Burnish.GroupedLawsTest:-grouped/1-fun-0-/1».pure,
    «-grouped/1-fun-1-/1», «-grouped/1-fun-0-/1», pair, pure_bind, Term.getMapKeys_single, he k]
  cases hv : vals ps k with
  | nil => simp [look, hv, vals_cons, Erlang.maps.«put/3»]
  | cons a as =>
    have hl : Term.mapLookup e k = some (Term.list (a :: as)) := by rw [he k]; simp [look, hv]
    simp [look, hv, vals_cons, Erlang.erlang.«is_map/1», Term.true, Erlang.maps.«update/3», found_exists hl,
      Term.list]

theorem appended_all (m : Nat) (ps : List (Term × Term)) :
    ∀ qs acc, Holds qs acc →
      ∃ acc', steps («-appended/1-fun-1-/2» (D m)) (ps.map pair) acc = .ok acc' ∧ Holds (qs ++ ps) acc' := by
  induction ps with
  | nil => intro qs acc h; exact ⟨acc, rfl, by simpa using h⟩
  | cons p rest ih =>
    intro qs acc h
    obtain ⟨k, v⟩ := p
    obtain ⟨a, ha, hA⟩ := append_step m qs k v acc h
    obtain ⟨b, hb, hB⟩ := ih (qs ++ [(k, v)]) a hA
    refine ⟨b, ?_, by simpa using hB⟩
    simp only [List.map_cons, steps, ha, bind, Except.bind]
    exact hb

theorem grouped_all (m : Nat) (ps : List (Term × Term)) :
    ∃ acc, steps (Elixir.Enum.«-group_by/3-fun-0-/4» (D m) keyFun valueFun) (ps.map pair).reverse (.map []) =
      .ok acc ∧ Holds ps acc := by
  induction ps with
  | nil => exact ⟨_, rfl, holds_nil⟩
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    obtain ⟨a, ha, hA⟩ := ih
    obtain ⟨b, hb, hB⟩ := group_step m rest k v a hA
    refine ⟨b, ?_, hB⟩
    rw [List.map_cons, List.reverse_cons, steps_append, ha]
    simp [steps, hb, bind, Except.bind, pure, Except.pure]

theorem appended_fails (d : Dispatcher) (x acc : Term) (hx : ¬ IsPair x) :
    ∀ r, «-appended/1-fun-1-/2» d x acc ≠ .ok r := by
  intro r
  unfold «-appended/1-fun-1-/2»
  split
  · exact absurd ⟨_, _, rfl⟩ hx
  · simp

theorem grouped_fails (m : Nat) (x acc : Term) (hx : ¬ IsPair x) :
    ∀ r, Elixir.Enum.«-group_by/3-fun-0-/4» (D m) keyFun valueFun x acc ≠ .ok r := by
  intro r
  unfold Elixir.Enum.«-group_by/3-fun-0-/4»
  simp only [Erlang.program.«Elixir.Burnish.GroupedLawsTest:-grouped/1-fun-1-/1».pure, «-grouped/1-fun-1-/1»]
  split
  · exact absurd ⟨_, _, rfl⟩ hx
  · simp [bind, Except.bind]

theorem appended_steps (m : Nat) (l : List Term) :
    «appended/1» (D (m + 1)) (Term.list l) = steps («-appended/1-fun-1-/2» (D m)) l (.map []) := by
  have foldl : ∀ acc, Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (D (m + 1)) (Term.list l) acc
      (.function false "Elixir.Burnish.GroupedLawsTest" "-appended/1-fun-1-" 2 #[]) =
      steps («-appended/1-fun-1-/2» (D m)) l acc := by
    induction l with
    | nil =>
      intro acc; rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
      simp [Term.list, steps, Erlang.erlang.«is_function/2», Term.true]
    | cons x rest ih =>
      intro acc; rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
      simp only [Term.list, steps, ih, Erlang.program.«Elixir.Burnish.GroupedLawsTest:-appended/1-fun-1-/2».pure]
  unfold «appended/1»
  simp only [pure_bind]
  rw [← foldl]
  unfold Elixir.Enum.«reduce/3»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem foldl_cons_list (ys zs : List Term) :
    ys.foldl (fun a y => Term.cons y a) (Term.list zs) = Term.list (ys.reverse ++ zs) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]; exact ih (y :: zs)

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

theorem grouped_steps (m : Nat) (l : List Term) :
    «grouped/1» (D (m + 1)) (Term.list l) =
      steps (Elixir.Enum.«-group_by/3-fun-0-/4» (D m) keyFun valueFun) l.reverse (.map []) := by
  have foldl : ∀ (r : List Term) acc, Elixir.Enum.«-group_by/3-lists^foldl/2-/3» (D (m + 1)) (Term.list r) acc
      (.function false "Elixir.Enum" "-group_by/3-fun-0-" 2 #[keyFun, valueFun]) =
      steps (Elixir.Enum.«-group_by/3-fun-0-/4» (D m) keyFun valueFun) r acc := by
    intro r
    induction r with
    | nil =>
      intro acc; rw [Elixir.Enum.«-group_by/3-lists^foldl/2-/3».eq_def]
      simp [Term.list, steps, Erlang.erlang.«is_function/2», Term.true]
    | cons x rest ih =>
      intro acc; rw [Elixir.Enum.«-group_by/3-lists^foldl/2-/3».eq_def]
      simp only [Term.list, steps, ih, Erlang.program.«Elixir.Enum:-group_by/3-fun-0-/2».pure]
  unfold «grouped/1» Elixir.Enum.«group_by/3»
  simp only [pure_bind, enum_reverse_list]
  rw [← foldl]
  cases l.reverse <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem pairs_of (l : List Term) (h : ∀ x ∈ l, IsPair x) : ∃ ps : List (Term × Term), l = ps.map pair := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    obtain ⟨k, v, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ps, rfl⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨(k, v) :: ps, rfl⟩

theorem holds_same {ps : List (Term × Term)} {a b : Term} (ha : Holds ps a) (hb : Holds ps b) :
    Term.compareExact (Term.fuel a b) a b = .eq := by
  obtain ⟨e1, rfl, h1⟩ := ha
  obtain ⟨e2, rfl, h2⟩ := hb
  apply Term.map_compareExact_eq_of_lookup
  intro q
  rw [h1 q, h2 q]
  cases look ps q with
  | none => exact Option.Rel.none
  | some x => exact Option.Rel.some (Term.compareExact_self x)

/-- Values appended per key with `Map.update/4` and `Enum.group_by/3`
return equal maps whenever either returns. -/
theorem grouped_list (m : Nat) (l : List Term) :
    Related («appended/1» (D (m + 1)) (Term.list l)) («grouped/1» (D (m + 1)) (Term.list l)) := by
  rw [appended_steps, grouped_steps]
  by_cases h : ∀ x ∈ l, IsPair x
  · obtain ⟨ps, rfl⟩ := pairs_of l h
    obtain ⟨a, ha, hA⟩ := appended_all m ps [] (.map []) holds_nil
    obtain ⟨b, hb, hB⟩ := grouped_all m ps
    simp only [List.nil_append] at hA
    have hab := holds_same hA hB
    rw [ha, hb]
    refine ⟨fun v hv => ?_, fun w hw => ?_⟩
    · cases hv; exact ⟨b, rfl, hab⟩
    · cases hw; exact ⟨a, rfl, hab⟩
  · obtain ⟨y, hy, hny⟩ : ∃ y ∈ l, ¬ IsPair y :=
      Classical.byContradiction fun hc => h fun x hx => Classical.byContradiction fun hnx => hc ⟨x, hx, hnx⟩
    have f1 := steps_fails _ y (fun acc r => appended_fails (D m) y acc hny r) l hy (.map [])
    have f2 := steps_fails _ y (fun acc r => grouped_fails m y acc hny r) l.reverse
      (List.mem_reverse.mpr hy) (.map [])
    exact ⟨fun v hv => absurd hv (f1 v), fun w hw => absurd hw (f2 w)⟩

end GroupedLaws
