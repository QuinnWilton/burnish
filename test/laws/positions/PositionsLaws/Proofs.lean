module

public import Elixir.Burnish.Positions
public import Elixir.Burnish.PositionsLawsTest

@[expose] public section

namespace PositionsLaws

open Lynx
open Elixir.Burnish.Positions
open Elixir.Burnish.PositionsLawsTest

/-- The table `evaluated?/3` states holds of position `p` in `t`, where
the file aliases the names `al`. -/
abbrev Ev (al t p : Term) : Prop := «evaluated?/3» t p al = .ok (.atom "true")

/-- Every position in a list of them satisfies `P`. -/
def Every (P : Term → Prop) : Term → Prop
  | .cons p ps => P p ∧ Every P ps
  | _ => True

theorem every_mono {P Q : Term → Prop} (h : ∀ p, P p → Q p) (l : Term) :
    Every P l → Every Q l := by
  induction l using Every.induct with
  | case1 p ps ih => exact fun ⟨hp, hps⟩ => ⟨h p hp, ih hps⟩
  | case2 t nc =>
    intro _
    unfold Every
    split
    · exact (nc _ _ rfl).elim
    · trivial

theorem under_every {P : Term → Prop} (s l : Term) (e : Every P l) :
    ∃ r, «under/2» s l = .ok r ∧ Every (fun p => ∃ q, p = .cons s q ∧ P q) r := by
  induction l using «under/2».induct with
  | case1 p ps ih =>
    obtain ⟨hp, hps⟩ := e
    obtain ⟨r, hr, er⟩ := ih hps
    refine ⟨.cons (.cons s p) r, ?_, ⟨p, rfl, hp⟩, er⟩
    rw [«under/2».eq_def]
    simp [hr]
  | case2 t nc =>
    refine ⟨.nil, ?_, by simp [Every]⟩
    rw [«under/2».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · rfl

theorem concat_every {P : Term → Prop} (a b : Term) (ea : Every P a) (eb : Every P b) :
    ∃ r, «concat/2» a b = .ok r ∧ Every P r := by
  induction a using «concat/2».induct with
  | case1 p ps ih =>
    obtain ⟨hp, hps⟩ := ea
    obtain ⟨r, hr, er⟩ := ih hps
    refine ⟨.cons p r, ?_, hp, er⟩
    rw [«concat/2».eq_def]
    simp [hr]
  | case2 t nc =>
    refine ⟨b, ?_, eb⟩
    rw [«concat/2».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · rfl

theorem all_of_every (al t l : Term) (e : Every (Ev al t) l) :
    «all_evaluated?/3» t l al = .ok (.atom "true") := by
  induction l using «all_evaluated?/3».induct with
  | case1 p ps ih =>
    obtain ⟨hp, hps⟩ := e
    rw [«all_evaluated?/3».eq_def]
    simp [hp, ih hps]
  | case2 l nc =>
    rw [«all_evaluated?/3».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · rfl

/-! What the pieces return. -/

theorem isMember_bool (v : Term) (l : List Term) :
    Term.isMember v l = .atom "true" ∨ Term.isMember v l = .atom "false" := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    rw [Term.isMember_cons]
    split
    · simp
    · exact ih

theorem isMember_ok_bool (v : Term) (l : List Term) :
    (Except.ok (Term.isMember v l) : Except Exception Term) = .ok (.atom "true") ∨
      (Except.ok (Term.isMember v l) : Except Exception Term) = .ok (.atom "false") := by
  rcases isMember_bool v l with h | h <;> simp [h]

theorem member_bool (v : Term) (l : List Term) :
    Erlang.lists.«member/2» v (Term.list l) = .ok (.atom "true") ∨
      Erlang.lists.«member/2» v (Term.list l) = .ok (.atom "false") := by
  rw [Erlang.lists.«member/2_list»]
  split <;> simp [Term.true, Term.false]

/-- A computation that returns a boolean. -/
abbrev IsBool (r : Except Exception Term) : Prop :=
  r = .ok (.atom "true") ∨ r = .ok (.atom "false")

theorem orElse_bool {a b : Except Exception Term} {bad : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.orElse a b bad) := by
  rcases ha with rfl | rfl
  · simp [IsBool]
  · simpa using hb

theorem andAlso_bool {a b : Except Exception Term} {bad : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.andAlso a b bad) := by
  rcases ha with rfl | rfl
  · simpa using hb
  · simp [IsBool]

theorem bind_bool {a : Except Exception Term} {k : Term → Except Exception Term}
    (ha : ∃ v, a = .ok v) (hk : ∀ v, IsBool (k v)) : IsBool (a >>= k) := by
  obtain ⟨v, rfl⟩ := ha
  exact hk v

theorem arity_returns (l : Term) : ∃ i : Int, «arity/1» l = .ok (.integer i) := by
  induction l using «arity/1».induct with
  | case1 a args ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i + 1, ?_⟩
    rw [«arity/1».eq_def]
    simp [hi]
  | case2 l nc =>
    refine ⟨0, ?_⟩
    rw [«arity/1».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · rfl

theorem exact_bool (a b : Term) : IsBool (Erlang.erlang.«=:=/2» a b) := by
  unfold Erlang.erlang.«=:=/2»
  split <;> simp [IsBool, Term.true, Term.false]

theorem listed_bool (m l : Term) : IsBool («listed?/2» m l) := by
  induction l using «listed?/2».induct with
  | case1 name names ih =>
    rw [«listed?/2».eq_def]
    exact orElse_bool (exact_bool _ _) ih
  | case2 l nc =>
    rw [«listed?/2».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · simp [IsBool]

theorem not_bool {r : Except Exception Term} (h : IsBool r) :
    IsBool (r >>= Erlang.erlang.«not/1») := by
  rcases h with rfl | rfl <;> simp [IsBool, Erlang.erlang.«not/1»]

theorem known_bool (f l : Term) : IsBool («known?/2» f l) := by
  unfold «known?/2»
  exact orElse_bool (listed_bool _ _) (member_bool _ _)

theorem evaluates_bool (f args al : Term) : IsBool («evaluates_arguments?/3» f args al) := by
  obtain ⟨i, hi⟩ := arity_returns args
  unfold «evaluates_arguments?/3»
  split <;> first
    | (simp [IsBool]; done)
    | exact orElse_bool (isMember_ok_bool _ _) (bind_bool ⟨_, hi⟩ fun _ => known_bool _ _)
    | exact andAlso_bool (isMember_ok_bool _ _) (not_bool (listed_bool _ _))

theorem is_list_bool (x : Term) :
    Erlang.erlang.«is_list/1» x = .ok (.atom "true") ∨
      Erlang.erlang.«is_list/1» x = .ok (.atom "false") := by
  cases x <;> simp [Erlang.erlang.«is_list/1»]

theorem class_returns (f : Term) : ∃ c, «class/1» f = .ok c := by
  unfold «class/1»
  split <;> exact ⟨_, rfl⟩

/-! Sizes, for the induction. -/

theorem size_third (a b c : Term) : sizeOf c < sizeOf (Term.tuple ⟨[a, b, c]⟩) := by
  simp; omega

theorem size_first (a b : Term) : sizeOf a < sizeOf (Term.tuple ⟨[a, b]⟩) := by
  simp; omega

theorem size_second (a b : Term) : sizeOf b < sizeOf (Term.tuple ⟨[a, b]⟩) := by
  simp; omega

theorem size_head (h t : Term) : sizeOf h < sizeOf (Term.cons h t) := by
  simp; omega

theorem size_tail (h t : Term) : sizeOf t < sizeOf (Term.cons h t) := by
  simp; omega

/-! The spec, a clause at a time. -/

theorem ev_nil (al t : Term) : Ev al t .nil := by
  unfold Ev
  rw [«evaluated?/3».eq_def]
  rfl

theorem ev_call {al f m args q c : Term} (hl : Erlang.erlang.«is_list/1» args = .ok (.atom "true"))
    (hc : «class/1» f = .ok c) :
    «evaluated?/3» (.tuple ⟨[f, m, args]⟩) (.cons (.integer 2) q) al =
      «argument?/5» c f args q al := by
  rw [«evaluated?/3».eq_def]
  simp [hl, hc, Lynx.Except.guard_ok]

theorem ev_first {a b q : Term} :
    «evaluated?/3» (.tuple ⟨[a, b]⟩) (.cons (.integer 0) q) al = «evaluated?/3» a q al := by
  rw [«evaluated?/3».eq_def]
  simp

theorem ev_second {a b q : Term} :
    «evaluated?/3» (.tuple ⟨[a, b]⟩) (.cons (.integer 1) q) al = «evaluated?/3» b q al := by
  rw [«evaluated?/3».eq_def]
  simp

theorem ev_head {h t q : Term} :
    «evaluated?/3» (.cons h t) (.cons (.integer 0) q) al = «evaluated?/3» h q al := by
  rw [«evaluated?/3».eq_def]
  simp

theorem ev_tail {h t q : Term} :
    «evaluated?/3» (.cons h t) (.cons (.integer 1) q) al = «evaluated?/3» t q al := by
  rw [«evaluated?/3».eq_def]
  simp

/-! The positions `positions/2` gives are evaluated. -/

theorem every_nil {P : Term → Prop} : Every P .nil := by simp [Every]

theorem every_one {P : Term → Prop} (h : P .nil) : Every P (Term.list [.nil]) := by
  simp [Term.list, Every, h]

/-- A position `call/4` gives within a call: the call itself, or one of its
arguments' positions that the spec says is evaluated. -/
abbrev CallPos (al c f args p : Term) : Prop :=
  p = .nil ∨ ∃ q, p = .cons (.integer 2) q ∧ «argument?/5» c f args q al = .ok (.atom "true")

/-- What the positions of `t` satisfy, for every `t` no larger than `args`. -/
abbrev Below (al args : Term) : Prop :=
  ∀ u, sizeOf u ≤ sizeOf args → ∃ r, «positions/2» u al = .ok r ∧ Every (Ev al u) r

theorem call_every (al c f args : Term) (ih : Below al args) :
    ∃ r, «call/4» c f args al = .ok r ∧ Every (CallPos al c f args) r := by
  rw [«call/4».eq_def]
  split
  · rename_i form l right
    obtain ⟨r0, h0, e0⟩ := ih right (by
      have := size_head right .nil; have := size_tail l (.cons right .nil); omega)
    obtain ⟨r1, h1, e1⟩ := under_every (.integer 0) r0 e0
    obtain ⟨r2, h2, e2⟩ := under_every (.integer 1) r1 e1
    obtain ⟨r3, h3, e3⟩ := under_every (.integer 2) r2 e2
    refine ⟨r3, by simp [h0, h1, h2, h3], every_mono ?_ r3 e3⟩
    rintro p ⟨q2, rfl, q1, rfl, q0, rfl, hq⟩
    refine Or.inr ⟨_, rfl, ?_⟩
    rw [«argument?/5».eq_def]
    exact hq
  · exact ⟨.nil, rfl, every_nil⟩
  · dsimp only
    split
    · rename_i form left f' m' a' _ _
      have := size_third f' m' a'
      have := size_head (.tuple ⟨[f', m', a']⟩) .nil
      have := size_head left (.cons (.tuple ⟨[f', m', a']⟩) .nil)
      have := size_tail left (.cons (.tuple ⟨[f', m', a']⟩) .nil)
      obtain ⟨rL, hL, eL⟩ := ih left (by omega)
      obtain ⟨r13, h13, e13⟩ := under_every (.integer 0) rL eL
      rcases is_list_bool a' with hl | hl
      · rcases evaluates_bool f' (.cons left a') al with he | he
        · obtain ⟨rA, hA, eA⟩ := ih a' (by omega)
          obtain ⟨r8, h8, e8⟩ := under_every (.integer 2) rA eA
          obtain ⟨r10, h10, e10⟩ := under_every (.integer 0) r8 e8
          obtain ⟨r11, h11, e11⟩ := under_every (.integer 1) r10 e10
          obtain ⟨r14, h14, e14⟩ := concat_every (P := fun q =>
              «argument?/5» (.atom "pipe") f (.cons left (.cons (.tuple ⟨[f', m', a']⟩) .nil)) q al =
                .ok (.atom "true")) r13 r11
            (every_mono (by rintro p ⟨q, rfl, hq⟩; rw [«argument?/5».eq_def]; exact hq) r13 e13)
            (every_mono (by
              rintro p ⟨q1, rfl, q0, rfl, q2, rfl, hq⟩
              rw [«argument?/5».eq_def]
              simp [hl, he, hq, Lynx.Except.guard_ok]) r11 e11)
          obtain ⟨r15, h15, e15⟩ := under_every (.integer 2) r14 e14
          refine ⟨.cons .nil r15, ?_, Or.inl rfl,
            every_mono (by rintro p ⟨q, rfl, hq⟩; exact Or.inr ⟨q, rfl, hq⟩) r15 e15⟩
          simp [hl, he, hL, hA, h8, h10, h11, h13, h14, h15, Lynx.Except.guard_ok]
        · obtain ⟨r10, h10, e10⟩ := under_every (P := fun _ => False) (.integer 0) .nil every_nil
          obtain ⟨r11, h11, e11⟩ := under_every (.integer 1) r10 e10
          obtain ⟨r14, h14, e14⟩ := concat_every (P := fun q =>
              «argument?/5» (.atom "pipe") f (.cons left (.cons (.tuple ⟨[f', m', a']⟩) .nil)) q al =
                .ok (.atom "true")) r13 r11
            (every_mono (by rintro p ⟨q, rfl, hq⟩; rw [«argument?/5».eq_def]; exact hq) r13 e13)
            (every_mono (by rintro p ⟨q1, rfl, q0, rfl, ⟨⟩⟩) r11 e11)
          obtain ⟨r15, h15, e15⟩ := under_every (.integer 2) r14 e14
          refine ⟨.cons .nil r15, ?_, Or.inl rfl,
            every_mono (by rintro p ⟨q, rfl, hq⟩; exact Or.inr ⟨q, rfl, hq⟩) r15 e15⟩
          simp [hl, he, hL, h10, h11, h13, h14, h15, Lynx.Except.guard_ok]
      · obtain ⟨r15, h15, e15⟩ := under_every (.integer 2) r13 e13
        refine ⟨.cons .nil r15, ?_, Or.inl rfl, every_mono ?_ r15 e15⟩
        · simp [hl, hL, h13, h15, Lynx.Except.guard_ok]
        · rintro p ⟨q, rfl, q0, rfl, hq⟩
          refine Or.inr ⟨_, rfl, ?_⟩
          rw [«argument?/5».eq_def]
          exact hq
    · split
      · rename_i form left right _ _ _
        obtain ⟨rL, hL, eL⟩ := ih left (by
          have := size_head left (.cons right .nil); omega)
        obtain ⟨r13, h13, e13⟩ := under_every (.integer 0) rL eL
        obtain ⟨r15, h15, e15⟩ := under_every (.integer 2) r13 e13
        refine ⟨.cons .nil r15, ?_, Or.inl rfl, every_mono ?_ r15 e15⟩
        · simp [hL, h13, h15]
        · rintro p ⟨q, rfl, q0, rfl, hq⟩
          refine Or.inr ⟨_, rfl, ?_⟩
          rw [«argument?/5».eq_def]
          exact hq
      · rcases evaluates_bool f args al with he | he
        · obtain ⟨rA, hA, eA⟩ := ih args (Nat.le_refl _)
          obtain ⟨r2, h2, e2⟩ := under_every (.integer 2) rA eA
          refine ⟨.cons .nil r2, ?_, Or.inl rfl, every_mono ?_ r2 e2⟩
          · simp [he, hA, h2]
          · rintro p ⟨q, rfl, hq⟩
            refine Or.inr ⟨_, rfl, ?_⟩
            rw [«argument?/5».eq_def]
            simp [he, hq]
        · exact ⟨_, by simp [he], every_one (Or.inl rfl)⟩
      · exact ⟨_, rfl, every_one (Or.inl rfl)⟩

theorem positions_every (al : Term) (n : Nat) :
    ∀ t : Term, sizeOf t < n → ∃ r, «positions/2» t al = .ok r ∧ Every (Ev al t) r := by
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t ht
    rw [«positions/2».eq_def]
    dsimp only
    split
    · rename_i f m args
      have hs := size_third f m args
      rcases is_list_bool args with hl | hl
      · obtain ⟨c, hc⟩ := class_returns f
        obtain ⟨r, hr, er⟩ := call_every al c f args (fun u hu => ih u (by omega))
        refine ⟨r, by simp [hl, hc, hr, Lynx.Except.guard_ok], every_mono ?_ r er⟩
        rintro p (rfl | ⟨q, rfl, hq⟩)
        · exact ev_nil _ _
        · unfold Ev
          rw [ev_call hl hc]
          exact hq
      · exact ⟨.nil, by simp [hl, Lynx.Except.guard_ok], every_nil⟩
    · split
      · rename_i a b _
        obtain ⟨ra, ha, ea⟩ := ih a (by have := size_first a b; omega)
        obtain ⟨rb, hb, eb⟩ := ih b (by have := size_second a b; omega)
        obtain ⟨r0, h0, e0⟩ := under_every (.integer 0) ra ea
        obtain ⟨r1, h1, e1⟩ := under_every (.integer 1) rb eb
        obtain ⟨r, hr, er⟩ := concat_every (P := Ev al (.tuple ⟨[a, b]⟩)) r0 r1
          (every_mono (fun p ⟨q, hp, hq⟩ => by subst hp; unfold Ev; rw [ev_first]; exact hq) r0 e0)
          (every_mono (fun p ⟨q, hp, hq⟩ => by subst hp; unfold Ev; rw [ev_second]; exact hq) r1 e1)
        exact ⟨r, by simp [ha, hb, h0, h1, hr], er⟩
      · rename_i h tl _
        obtain ⟨ra, ha, ea⟩ := ih h (by have := size_head h tl; omega)
        obtain ⟨rb, hb, eb⟩ := ih tl (by have := size_tail h tl; omega)
        obtain ⟨r0, h0, e0⟩ := under_every (.integer 0) ra ea
        obtain ⟨r1, h1, e1⟩ := under_every (.integer 1) rb eb
        obtain ⟨r, hr, er⟩ := concat_every (P := Ev al (.cons h tl)) r0 r1
          (every_mono (fun p ⟨q, hp, hq⟩ => by subst hp; unfold Ev; rw [ev_head]; exact hq) r0 e0)
          (every_mono (fun p ⟨q, hp, hq⟩ => by subst hp; unfold Ev; rw [ev_tail]; exact hq) r1 e1)
        exact ⟨r, by simp [ha, hb, h0, h1, hr], er⟩
      · exact ⟨.nil, rfl, every_nil⟩

theorem positions_evaluated (t al : Term) :
    «positions_evaluated:ensures/2» t al = .ok (.atom "true") := by
  obtain ⟨r, hr, er⟩ := positions_every al (sizeOf t + 1) t (by omega)
  simp [«positions_evaluated:ensures/2», hr, all_of_every al t r er]

/-! `at/2` and `put/3` a step at a time. -/

/-- The element one step names: a tuple's, or a list cell's head or tail. -/
def child : Term → Term → Option Term
  | .tuple ⟨[a, _]⟩, .integer 0 => some a
  | .tuple ⟨[_, b]⟩, .integer 1 => some b
  | .tuple ⟨[a, _, _]⟩, .integer 0 => some a
  | .tuple ⟨[_, b, _]⟩, .integer 1 => some b
  | .tuple ⟨[_, _, c]⟩, .integer 2 => some c
  | .cons h _, .integer 0 => some h
  | .cons _ t, .integer 1 => some t
  | _, _ => none

/-- `t` with the element one step names replaced by `x`. -/
def setChild : Term → Term → Term → Term
  | .tuple ⟨[_, b]⟩, .integer 0, x => .tuple ⟨[x, b]⟩
  | .tuple ⟨[a, _]⟩, .integer 1, x => .tuple ⟨[a, x]⟩
  | .tuple ⟨[_, b, c]⟩, .integer 0, x => .tuple ⟨[x, b, c]⟩
  | .tuple ⟨[a, _, c]⟩, .integer 1, x => .tuple ⟨[a, x, c]⟩
  | .tuple ⟨[a, b, _]⟩, .integer 2, x => .tuple ⟨[a, b, x]⟩
  | .cons _ t, .integer 0, x => .cons x t
  | .cons h _, .integer 1, x => .cons h x
  | t, _, _ => t

theorem at_step (t s q : Term) :
    «at/2» t (.cons s q) =
      match child t s with
      | some x => «at/2» x q
      | none => .ok (.atom "error") := by
  rw [«at/2».eq_def]
  split <;> (try unfold child) <;> (try split) <;> (try simp_all) <;>
    (rename_i h; split at h <;> simp_all)

theorem child_set_same {t s x y : Term} (h : child t s = some y) :
    child (setChild t s x) s = some x := by
  unfold child at h
  split at h <;> simp_all [setChild, child]

theorem child_set_other {t s s' x y : Term} (h : child t s = some y) (ne : s' ≠ s) :
    child (setChild t s x) s' = child t s' := by
  unfold child at h
  split at h <;> simp only [setChild] <;> unfold child <;> split <;> simp_all

/-- Induction over a position, a step at a time. -/
theorem step_induct {motive : Term → Prop}
    (cons : ∀ s q, motive q → motive (.cons s q))
    (other : ∀ t, (∀ s q, t = .cons s q → False) → motive t) : ∀ t, motive t :=
  fun t => Every.induct motive cons other t

theorem at_returns (t p : Term) : ∃ v, «at/2» t p = .ok v := by
  induction p using step_induct generalizing t with
  | cons s q ih =>
    rw [at_step]
    split
    · exact ih _
    · exact ⟨_, rfl⟩
  | other p np =>
    rw [«at/2».eq_def]
    split <;> simp_all

theorem put_returns (n : Term) (p : Term) : ∀ t e, «put/3» t p n ≠ .error e := by
  induction p using step_induct with
  | cons s q ih =>
    intro t e h
    rw [«put/3».eq_def] at h
    split at h <;> simp only [bind, Except.bind, pure, Except.pure] at h <;>
      (try split at h) <;> (try split at h) <;> simp_all
  | other p np =>
    intro t e h
    rw [«put/3».eq_def] at h
    split at h <;> simp_all

theorem put_ok {t s q n c : Term}
    (h : «put/3» t (.cons s q) n = .ok (.tuple ⟨[.atom "ok", c]⟩)) :
    ∃ x x', child t s = some x ∧ «put/3» x q n = .ok (.tuple ⟨[.atom "ok", x']⟩) ∧
      c = setChild t s x' := by
  rw [«put/3».eq_def] at h
  split at h <;> simp only [bind, Except.bind, pure, Except.pure] at h <;>
    (try split at h) <;> (try split at h) <;> simp_all [child, setChild]

theorem put_of {t s q n x x' : Term} (hc : child t s = some x)
    (hp : «put/3» x q n = .ok (.tuple ⟨[.atom "ok", x']⟩)) :
    «put/3» t (.cons s q) n = .ok (.tuple ⟨[.atom "ok", setChild t s x']⟩) := by
  unfold child at hc
  split at hc <;> simp only [Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
    rw [«put/3».eq_def] <;> simp [hp, setChild]

/-- PutGet: put `n` where `at/2` finds something, and `at/2` finds `n`. -/
theorem put_get (n : Term) (p : Term) : ∀ t v,
    «at/2» t p = .ok (.tuple ⟨[.atom "ok", v]⟩) →
      ∃ c, «put/3» t p n = .ok (.tuple ⟨[.atom "ok", c]⟩) ∧
        «at/2» c p = .ok (.tuple ⟨[.atom "ok", n]⟩) := by
  induction p using step_induct with
  | cons s q ih =>
    intro t v h
    rw [at_step] at h
    split at h
    · rename_i x hx
      obtain ⟨c, hc, hac⟩ := ih x v h
      refine ⟨setChild t s c, put_of hx hc, ?_⟩
      rw [at_step, child_set_same hx]
      exact hac
    · simp at h
  | other p np =>
    intro t v h
    rw [«at/2».eq_def] at h
    split at h
    · refine ⟨n, ?_, ?_⟩
      · rw [«put/3».eq_def]; rfl
      · rw [«at/2».eq_def]; rfl
    all_goals simp_all

theorem apart_cons {s s' q q' : Term}
    (h : «apart?/2» (.cons s q) (.cons s' q') = .ok (.atom "true")) (same : s' = s) :
    «apart?/2» q q' = .ok (.atom "true") := by
  subst same
  rw [«apart?/2».eq_def] at h
  simp only at h
  rw [Lynx.Except.orElse_eq_true] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd ((Erlang.erlang.«=/=/2_iff» _ _).mp h) (by simp [Term.true])
  · exact h

/-- Putting `n` at `p` leaves what is at any position apart from `p`. -/
theorem put_frame (n : Term) (p : Term) : ∀ t q c,
    «apart?/2» p q = .ok (.atom "true") →
      «put/3» t p n = .ok (.tuple ⟨[.atom "ok", c]⟩) → «at/2» c q = «at/2» t q := by
  induction p using step_induct with
  | cons s rest ih =>
    intro t q c ha hp
    obtain ⟨x, x', hx, hpx, rfl⟩ := put_ok hp
    by_cases hq : ∃ s' q', q = .cons s' q'
    · obtain ⟨s', q', rfl⟩ := hq
      by_cases same : s' = s
      · subst same
        rw [at_step, at_step, child_set_same hx, hx]
        exact ih x q' x' (apart_cons ha rfl) hpx
      · rw [at_step, at_step, child_set_other hx same]
    · rw [«apart?/2».eq_def] at ha
      split at ha <;> simp_all
  | other p np =>
    intro t q c ha _
    rw [«apart?/2».eq_def] at ha
    split at ha <;> simp_all

theorem put_finds (t p n : Term) : «put_finds:ensures/3» t p n = .ok (.atom "true") := by
  unfold «put_finds:ensures/3» «put_finds?/3»
  obtain ⟨v, hv⟩ := at_returns t p
  rw [hv]
  simp only [bind, Except.bind]
  split
  · rename_i old
    obtain ⟨c, hc, hac⟩ := put_get n p t old hv
    simp [hc, hac]
  · rfl

theorem put_keeps (t p q n : Term) (req : «put_keeps:requires/4» t p q n = .ok Term.true) :
    «put_keeps:ensures/4» t p q n = .ok Term.true := by
  unfold «put_keeps:requires/4» at req
  unfold «put_keeps:ensures/4» «put_keeps?/4»
  cases hp : «put/3» t p n with
  | error e => exact (put_returns n p t e hp).elim
  | ok r =>
    simp only [bind, Except.bind]
    split
    · rename_i c
      obtain ⟨w, hw⟩ := at_returns t q
      rw [put_frame n p t q c req hp, hw]
      simp
    · rfl

end PositionsLaws
