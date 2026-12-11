module

public import Elixir.Burnish.UnionFind
public import Elixir.Burnish.UnionFindLawsTest

@[expose] public section

namespace UnionFindLaws

open Lynx
open Elixir.Burnish.UnionFind
open Elixir.Burnish.UnionFindLawsTest

/-- The parent `find/2` follows from `i`: a non-negative integer that
sorts before `i`. -/
def valid (p i : Term) : Bool :=
  match p with
  | .integer n => decide (0 ≤ n) && (Term.compare (Term.fuel p i) p i).isLT
  | _ => false

/-- The parent of `i` that `find/2` follows, if any. -/
def parentOf (uf i : Term) : Option Term :=
  match Term.getMapKeys [i] uf with
  | [p] => if valid p i then some p else none
  | _ => none

theorem find_unfold (uf i : Term) :
    «find/2» uf i = match parentOf uf i with
      | some p => «find/2» uf p
      | none => .ok i := by
  rw [«find/2».eq_def]
  simp only [parentOf, Lynx.Except.guard_eq]
  split
  · rename_i p hp
    cases p <;> simp [hp, valid, Lynx.Except.andAlso_eq, Erlang.erlang.«is_integer/1»,
      Erlang.erlang.«</2», bind, Except.bind, Lynx.Except.tryWith, Term.true, Term.false, pure, Except.pure]
    rename_i n
    by_cases h1 : 0 ≤ n <;> by_cases h2 : Term.compare ((Term.integer n).fuel i) (Term.integer n) i = .lt <;>
      simp [h1, h2]
  · simp [pure, Except.pure]

/-- `r` is a root of `uf`: `find/2` stops there. -/
abbrev Root (uf r : Term) : Prop := parentOf uf r = none

theorem find_root {uf r : Term} (h : Root uf r) : «find/2» uf r = .ok r := by
  rw [find_unfold, h]

theorem parentOf_valid {uf i p : Term} (h : parentOf uf i = some p) : valid p i = true := by
  unfold parentOf at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      assumption
    · simp at h
  · simp at h

theorem valid_spec {p i : Term} (h : valid p i = true) :
    ∃ m, p = .integer m ∧ 0 ≤ m ∧ (Term.compare (Term.fuel p i) p i).isLT := by
  cases p <;> simp_all [valid]

theorem parent_valid {uf i p : Term} (h : parentOf uf i = some p) :
    ∃ m, p = .integer m ∧ 0 ≤ m ∧ (Term.compare (Term.fuel p i) p i).isLT :=
  valid_spec (parentOf_valid h)

/-- `find/2` returns a root from every non-negative integer: the parent it
follows is a smaller one. -/
theorem find_integer (uf : Term) (k : Nat) :
    ∃ r, «find/2» uf (.integer k) = .ok r ∧ Root uf r ∧ ∃ m, r = .integer m ∧ 0 ≤ m := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [find_unfold]
    cases hp : parentOf uf (.integer k) with
    | none => exact ⟨_, rfl, hp, k, rfl, by omega⟩
    | some p =>
      obtain ⟨m, rfl, hm, lt⟩ := parent_valid hp
      simp [Ordering.isLT_iff_eq_lt, Int.compare_eq_lt] at lt
      obtain ⟨r, hr, root⟩ := ih m.toNat (by omega)
      rw [Int.toNat_of_nonneg hm] at hr
      exact ⟨r, hr, root⟩

/-- `find/2` returns a root from every id: from one that is not a
non-negative integer, it follows at most one parent to one that is. -/
theorem find_returns (uf i : Term) :
    ∃ r, «find/2» uf i = .ok r ∧ Root uf r ∧ (r = i ∨ ∃ m, r = .integer m ∧ 0 ≤ m) := by
  rw [find_unfold]
  cases hp : parentOf uf i with
  | none => exact ⟨_, rfl, hp, .inl rfl⟩
  | some p =>
    obtain ⟨m, rfl, hm, _⟩ := parent_valid hp
    obtain ⟨r, hr, root, shape⟩ := find_integer uf m.toNat
    rw [Int.toNat_of_nonneg hm] at hr
    exact ⟨r, hr, root, .inr shape⟩

theorem find_idempotent (uf x : Term)
    (requires : «find_idempotent:requires/2» uf x = .ok Term.true) :
    «find_idempotent:ensures/2» uf x = .ok Term.true := by
  obtain ⟨r, hr, root, -⟩ := find_returns uf x
  simp [«find_idempotent:ensures/2», hr, find_root root, bind, Except.bind]

/-! A union points one root at the other. -/

theorem exact_integer {x : Term} {k : Int}
    (h : Term.compareExact (Term.fuel x (.integer k)) x (.integer k) = .eq) : x = .integer k := by
  cases x <;> rw [Term.compareExact_step] at h <;> simp_all [Term.Compare.compareStep]

open Classical in
/-- After binding root `j` to root `i`, `j` has parent `i`; every other id
keeps its parent. -/
theorem parentOf_put (entries : List (Term × Term)) {i j : Int} (hi : 0 ≤ i) (hij : i < j)
    (x : Term) :
    parentOf (.map (Term.mapPut (.integer j) (.integer i) entries)) x =
      if x = .integer j then some (.integer i) else parentOf (.map entries) x := by
  by_cases hx : x = .integer j
  · subst hx
    simp [parentOf, Term.getMapKeys_mapPut, valid, hi, hij, Ordering.isLT_iff_eq_lt, Int.compare_eq_lt]
  · have ne : Term.compareExact (Term.fuel x (.integer j)) x (.integer j) ≠ .eq :=
      fun h => hx (exact_integer h)
    simp [parentOf, Term.getMapKeys_mapPut, hx, ne]

open Classical in
/-- Where `find/2` lands once root `rb` points at root `ra`. -/
noncomputable def moved (ra rb r : Term) : Term := if r = rb then ra else r

section Put

variable {entries : List (Term × Term)} {i j : Int} (hi : 0 ≤ i) (hij : i < j)
  (hra : Root (.map entries) (.integer i)) (hrb : Root (.map entries) (.integer j))

include hi hij hra hrb

theorem find_put_step (x r : Term) (hx : «find/2» (.map entries) x = .ok r)
    (ih : ∀ p, parentOf (.map entries) x = some p → ∀ r', «find/2» (.map entries) p = .ok r' →
      «find/2» (.map (Term.mapPut (.integer j) (.integer i) entries)) p =
        .ok (moved (.integer i) (.integer j) r')) :
    «find/2» (.map (Term.mapPut (.integer j) (.integer i) entries)) x =
      .ok (moved (.integer i) (.integer j) r) := by
  rw [find_unfold, parentOf_put entries hi hij]
  by_cases hxj : x = .integer j
  · subst hxj
    rw [find_root hrb] at hx
    cases hx
    have root : Root (.map (Term.mapPut (.integer j) (.integer i) entries)) (.integer i) := by
      unfold Root
      rw [parentOf_put entries hi hij]
      simpa [show i ≠ j by omega] using hra
    simp [find_root root, moved]
  · simp only [hxj, if_false]
    rw [find_unfold] at hx
    cases hp : parentOf (.map entries) x with
    | none =>
      simp only [hp, Except.ok.injEq] at hx
      subst hx
      simp [moved, hxj]
    | some p =>
      simp only [hp] at hx ⊢
      exact ih p hp r hx

theorem find_put_integer (k : Nat) (r : Term)
    (hx : «find/2» (.map entries) (.integer k) = .ok r) :
    «find/2» (.map (Term.mapPut (.integer j) (.integer i) entries)) (.integer k) =
      .ok (moved (.integer i) (.integer j) r) := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    apply find_put_step hi hij hra hrb _ r hx
    intro p hp r' hp'
    obtain ⟨m, rfl, hm, lt⟩ := parent_valid hp
    simp [Ordering.isLT_iff_eq_lt, Int.compare_eq_lt] at lt
    have := ih m.toNat (by omega) r'
    rw [Int.toNat_of_nonneg hm] at this
    exact this hp'

/-- Once root `j` points at root `i`, `find/2` gives `i` wherever it gave
`j`, and what it gave before everywhere else. -/
theorem find_put (x r : Term) (hx : «find/2» (.map entries) x = .ok r) :
    «find/2» (.map (Term.mapPut (.integer j) (.integer i) entries)) x =
      .ok (moved (.integer i) (.integer j) r) := by
  apply find_put_step hi hij hra hrb x r hx
  intro p hp r' hp'
  obtain ⟨m, rfl, hm, _⟩ := parent_valid hp
  have := find_put_integer hi hij hra hrb m.toNat r'
  rw [Int.toNat_of_nonneg hm] at this
  exact this hp'

end Put

/-! The laws. -/

theorem id_of {a : Term} (h : «id?/1» a = .ok Term.true) : ∃ i, a = .integer i ∧ 0 ≤ i := by
  simp only [«id?/1», Term.true, Lynx.Except.andAlso_eq_true] at h
  cases a <;> simp_all [Erlang.erlang.«is_integer/1»]

theorem map_of {uf : Term} (h : Erlang.erlang.«is_map/1» uf = .ok Term.true) :
    ∃ entries, uf = .map entries := by
  cases uf <;> simp_all [Erlang.erlang.«is_map/1»]

/-- The three ways `union/3` goes: its roots are one, or it points the
larger at the smaller. -/
theorem union_spec (entries : List (Term × Term)) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ i j, 0 ≤ i ∧ 0 ≤ j ∧
      «find/2» (.map entries) (.integer a) = .ok (.integer i) ∧
      «find/2» (.map entries) (.integer b) = .ok (.integer j) ∧
      Root (.map entries) (.integer i) ∧ Root (.map entries) (.integer j) ∧
      (i = j ∧ «union/3» (.map entries) (.integer a) (.integer b) = .ok (.map entries) ∨
       i < j ∧ «union/3» (.map entries) (.integer a) (.integer b) =
         .ok (.map (Term.mapPut (.integer j) (.integer i) entries)) ∨
       j < i ∧ «union/3» (.map entries) (.integer a) (.integer b) =
         .ok (.map (Term.mapPut (.integer i) (.integer j) entries))) := by
  obtain ⟨_, fa, ra, i, rfl, hi⟩ := find_integer (.map entries) a.toNat
  obtain ⟨_, fb, rb, j, rfl, hj⟩ := find_integer (.map entries) b.toNat
  rw [Int.toNat_of_nonneg ha] at fa
  rw [Int.toNat_of_nonneg hb] at fb
  refine ⟨i, j, hi, hj, fa, fb, ra, rb, ?_⟩
  simp only [«union/3», fa, fb, bind, Except.bind]
  rcases Int.lt_trichotomy i j with h | rfl | h
  · right; left
    exact ⟨h, by simp [h, show i ≠ j by omega, Erlang.maps.«put/3», pure, Except.pure]⟩
  · left; exact ⟨rfl, by simp [pure, Except.pure]⟩
  · right; right
    exact ⟨h, by simp [show ¬ i < j by omega, show i ≠ j by omega, Erlang.maps.«put/3»]⟩

theorem same_of {uf x y rx ry : Term} (hx : «find/2» uf x = .ok rx) (hy : «find/2» uf y = .ok ry)
    (h : rx = ry) : «same?/3» uf x y = .ok Term.true := by
  subst h
  simp [«same?/3», hx, hy, bind, Except.bind]

theorem union_joins (uf a b : Term)
    (requires : «union_joins:requires/3» uf a b = .ok Term.true) :
    «union_joins:ensures/3» uf a b = .ok Term.true := by
  simp only [«union_joins:requires/3», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨hm, ida⟩, idb⟩ := requires
  obtain ⟨entries, rfl⟩ := map_of hm
  obtain ⟨a, rfl, ha⟩ := id_of ida
  obtain ⟨b, rfl, hb⟩ := id_of idb
  obtain ⟨i, j, hi, hj, fa, fb, ra, rb, cases⟩ := union_spec entries a b ha hb
  unfold «union_joins:ensures/3»
  rcases cases with ⟨rfl, hu⟩ | ⟨lt, hu⟩ | ⟨gt, hu⟩
  · simpa [hu, bind, Except.bind] using same_of fa fb rfl
  · simpa [hu, bind, Except.bind] using
      same_of (find_put hi lt ra rb _ _ fa) (find_put hi lt ra rb _ _ fb)
        (by simp [moved, show i ≠ j by omega])
  · simpa [hu, bind, Except.bind] using
      same_of (find_put hj gt rb ra _ _ fa) (find_put hj gt rb ra _ _ fb)
        (by simp [moved, show j ≠ i by omega])

/-! Classes are compared by their roots, which are canonical: a root is
the law's own input or an integer. -/

theorem root_canonical {x r : Term} (hc : Term.Canonical x)
    (shape : r = x ∨ ∃ m, r = .integer m ∧ 0 ≤ m) : Term.Canonical r := by
  rcases shape with rfl | ⟨m, rfl, -⟩
  · exact hc
  · exact .integer m

open Classical in
theorem same_eval {uf x y rx ry : Term} (hx : «find/2» uf x = .ok rx) (hy : «find/2» uf y = .ok ry)
    (cx : Term.Canonical rx) (cy : Term.Canonical ry) :
    «same?/3» uf x y = .ok (if rx = ry then Term.true else Term.false) := by
  simp only [«same?/3», hx, hy, bind, Except.bind, Erlang.erlang.«=:=/2»]
  by_cases h : rx = ry
  · subst h; simp
  · have ne : Term.compareExact (Term.fuel rx ry) rx ry ≠ .eq :=
      fun e => h (Term.eq_of_canonical cx cy e)
    simp [h, ne]

/-- Two ids whose roots are canonical are in one class exactly when their
roots are one. -/
theorem eq_of_same {uf x y rx ry : Term} (hx : «find/2» uf x = .ok rx)
    (hy : «find/2» uf y = .ok ry) (cx : Term.Canonical rx) (cy : Term.Canonical ry)
    (h : «same?/3» uf x y = .ok (.atom "true")) : rx = ry := by
  have := same_eval hx hy cx cy
  rw [h] at this
  by_cases e : rx = ry
  · exact e
  · simp [e, Term.false] at this

theorem moved_canonical {ra rb r : Term} (ca : Term.Canonical ra) (cr : Term.Canonical r) :
    Term.Canonical (moved ra rb r) := by
  unfold moved; split <;> assumption

theorem moved_cases {ra rb rx ry : Term} (h : moved ra rb rx = moved ra rb ry) :
    rx = ry ∨ (rx = ra ∧ ry = rb) ∨ (rx = rb ∧ ry = ra) := by
  unfold moved at h
  split at h <;> split at h <;> simp_all

open Classical in
theorem or3 {l1 l2 l3 l4 l5 : Except Exception Term} {P1 P2 P3 P4 P5 : Prop}
    (h1 : l1 = .ok (if P1 then Term.true else Term.false))
    (h2 : l2 = .ok (if P2 then Term.true else Term.false))
    (h3 : l3 = .ok (if P3 then Term.true else Term.false))
    (h4 : l4 = .ok (if P4 then Term.true else Term.false))
    (h5 : l5 = .ok (if P5 then Term.true else Term.false))
    (h : P1 ∨ (P2 ∧ P3) ∨ (P4 ∧ P5)) :
    Lynx.Except.orElse (Lynx.Except.orElse l1 (Lynx.Except.andAlso l2 l3 true) true)
      (Lynx.Except.andAlso l4 l5 true) true = .ok Term.true := by
  subst h1 h2 h3 h4 h5
  by_cases p1 : P1 <;> by_cases p2 : P2 <;> by_cases p3 : P3 <;> by_cases p4 : P4 <;>
    by_cases p5 : P5 <;> simp_all [Term.true, Term.false]

theorem union_keeps (uf a b x y : Term) (cx : Term.Canonical x) (cy : Term.Canonical y)
    (requires : «union_keeps:requires/5» uf a b x y = .ok Term.true) :
    «union_keeps:ensures/5» uf a b x y = .ok Term.true := by
  simp only [«union_keeps:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hm, ida⟩, idb⟩, hs⟩ := requires
  obtain ⟨entries, rfl⟩ := map_of hm
  obtain ⟨a, rfl, ha⟩ := id_of ida
  obtain ⟨b, rfl, hb⟩ := id_of idb
  obtain ⟨rx, fx, -, sx⟩ := find_returns (.map entries) x
  obtain ⟨ry, fy, -, sy⟩ := find_returns (.map entries) y
  have same := eq_of_same fx fy (root_canonical cx sx) (root_canonical cy sy) hs
  obtain ⟨i, j, hi, hj, fa, fb, ra, rb, cases⟩ := union_spec entries a b ha hb
  unfold «union_keeps:ensures/5»
  rcases cases with ⟨rfl, hu⟩ | ⟨lt, hu⟩ | ⟨gt, hu⟩
  · simpa [hu, bind, Except.bind] using same_of fx fy same
  · simpa [hu, bind, Except.bind] using
      same_of (find_put hi lt ra rb _ _ fx) (find_put hi lt ra rb _ _ fy) (by rw [same])
  · simpa [hu, bind, Except.bind] using
      same_of (find_put hj gt rb ra _ _ fx) (find_put hj gt rb ra _ _ fy) (by rw [same])

theorem union_only (uf a b x y : Term) (cx : Term.Canonical x) (cy : Term.Canonical y)
    (requires : «union_only:requires/5» uf a b x y = .ok Term.true) :
    «union_only:ensures/5» uf a b x y = .ok Term.true := by
  simp only [«union_only:requires/5», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hm, ida⟩, idb⟩, hs⟩ := requires
  obtain ⟨entries, rfl⟩ := map_of hm
  obtain ⟨a, rfl, ha⟩ := id_of ida
  obtain ⟨b, rfl, hb⟩ := id_of idb
  obtain ⟨rx, fx, -, sx⟩ := find_returns (.map entries) x
  obtain ⟨ry, fy, -, sy⟩ := find_returns (.map entries) y
  have crx := root_canonical cx sx
  have cry := root_canonical cy sy
  obtain ⟨i, j, hi, hj, fa, fb, ra, rb, cases⟩ := union_spec entries a b ha hb
  have ci : Term.Canonical (.integer i) := .integer i
  have cj : Term.Canonical (.integer j) := .integer j
  unfold «union_only:ensures/5»
  refine or3 (same_eval fx fy crx cry) (same_eval fx fa crx ci) (same_eval fy fb cry cj)
    (same_eval fx fb crx cj) (same_eval fy fa cry ci) ?_
  rcases cases with ⟨rfl, hu⟩ | ⟨lt, hu⟩ | ⟨gt, hu⟩
  · simp only [hu, bind, Except.bind] at hs
    exact .inl (eq_of_same fx fy crx cry hs)
  · simp only [hu, bind, Except.bind] at hs
    have fx' := find_put hi lt ra rb _ _ fx
    have fy' := find_put hi lt ra rb _ _ fy
    have := moved_cases
      (eq_of_same fx' fy' (moved_canonical ci crx) (moved_canonical ci cry) hs)
    exact this
  · simp only [hu, bind, Except.bind] at hs
    have fx' := find_put hj gt rb ra _ _ fx
    have fy' := find_put hj gt rb ra _ _ fy
    have := moved_cases
      (eq_of_same fx' fy' (moved_canonical cj crx) (moved_canonical cj cry) hs)
    rcases this with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)

end UnionFindLaws
