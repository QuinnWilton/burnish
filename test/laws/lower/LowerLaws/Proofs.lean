module

public import Elixir.Burnish.Lower
public import Elixir.Burnish.LowerLawsTest

@[expose] public section

/-!
What `Burnish.Lower.raise_like/2` builds lowers back to the term it was
given, whatever the original AST it reuses.

`lower/1` never raises, on any term (`lower_returns`); `raise_ast/2`
builds an AST that lowers back to a printable term (`raise_ast_lowers`);
`reuse/2` never raises on a printable term (`reuse_returns`). The law
follows by the check in `raise_like/2`: the candidate is kept only if it
lowers back, and otherwise the term is built afresh.
-/

namespace LowerLaws

open Lynx
open Elixir.Burnish.Lower
open Elixir.Burnish.LowerLawsTest

/-- A computation that returns, rather than raising. -/
abbrev Returns {α} (r : Except Exception α) : Prop := ∃ v, r = .ok v

@[simp] theorem returns_ok {α} (v : α) : Returns (.ok v : Except Exception α) := ⟨v, rfl⟩

theorem ret_bind {α β} {a : Except Exception α} {k : α → Except Exception β}
    (ha : Returns a) (hk : ∀ r, Returns (k r)) : Returns (a >>= k) := by
  obtain ⟨r, rfl⟩ := ha
  exact hk r

/-- A computation that returns a boolean. -/
abbrev IsBool (r : Except Exception Term) : Prop :=
  r = .ok (.atom "true") ∨ r = .ok (.atom "false")

theorem orElse_bool {a b : Except Exception Term} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.orElse a b true) := by
  rcases ha with rfl | rfl
  · simp [IsBool]
  · simpa using hb

/-- Whether code binds is a boolean on every term: an `or` over its parts. -/
theorem binds_bool (x : Term) : IsBool («binds?/1» x) := by
  induction x using «binds?/1».induct with
  | case1 => simp [«binds?/1», IsBool]
  | case2 form md args _ _ _ =>
    have h1 : IsBool («binds?/1» form) := by assumption
    have h2 : IsBool («binds?/1» args) := by assumption
    have e : «binds?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («binds?/1» form) («binds?/1» args) true := by
      rw [«binds?/1».eq_def]
      split <;> simp_all
    rw [e]
    exact orElse_bool h1 h2
  | case3 a b _ _ =>
    have h1 : IsBool («binds?/1» a) := by assumption
    have h2 : IsBool («binds?/1» b) := by assumption
    simpa [«binds?/1»] using orElse_bool h1 h2
  | case4 a b _ _ =>
    have h1 : IsBool («binds?/1» a) := by assumption
    have h2 : IsBool («binds?/1» b) := by assumption
    simpa [«binds?/1»] using orElse_bool h1 h2
  | case5 =>
    rw [«binds?/1».eq_def]
    split <;> simp_all [IsBool]

theorem opaque_returns (x : Term) : Returns («opaque/1» x) := by
  unfold «opaque/1»
  rcases binds_bool x with h | h <;> simp [h]

theorem literal_returns (v : Term) : Returns («literal/1» v) := by
  unfold «literal/1»
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»] <;>
    exact opaque_returns _

theorem key_returns (k : Term) : Returns («key/1» k) := by
  unfold «key/1»
  split <;> simp

theorem readable_returns (s : String) : Returns («readable?/1» (.atom s)) := by
  unfold «readable?/1»
  simp only [Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»,
    Lynx.Except.ok_bind]
  unfold Term.Bitstring.extract
  split
  · dsimp only
    split
    · split <;> simp
    · simp
  · simp

theorem readable_bool (s : String) : IsBool («readable?/1» (.atom s)) := by
  unfold «readable?/1»
  simp only [Erlang.erlang.«atom_to_binary/1», Erlang.erlang.«atom_to_binary/2»,
    Lynx.Except.ok_bind]
  unfold Term.Bitstring.extract
  split
  · dsimp only
    split
    · split <;> simp [IsBool]
    · simp [IsBool]
  · simp [IsBool]

theorem ret_guard {c : Except Exception Term} {b n : Unit → Except Exception α}
    (hc : Returns c) (hb : c = .ok (.atom "true") → Returns (b ())) (hn : Returns (n ())) :
    Returns (Lynx.Except.guard c b n) := by
  obtain ⟨v, rfl⟩ := hc
  rw [Lynx.Except.guard_ok]
  split
  · exact hb rfl
  · exact hn

theorem is_atom_returns (x : Term) : Returns (Erlang.erlang.«is_atom/1» x) := by
  cases x <;> simp [Erlang.erlang.«is_atom/1»]

theorem atoms_returns (x y : Term) :
    Returns (Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» x) (Erlang.erlang.«is_atom/1» y)) := by
  cases x <;> cases y <;> simp [Erlang.erlang.«is_atom/1»]

theorem atoms_true {x y : Term}
    (h : Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» x) (Erlang.erlang.«is_atom/1» y) =
      .ok (.atom "true")) : ∃ s, x = .atom s := by
  cases x <;> simp [Erlang.erlang.«is_atom/1»] at h ⊢

theorem variable_returns (s : String) (context : Term) :
    Returns («variable/2» (.atom s) context) := by
  unfold «variable/2»
  split
  · obtain ⟨r, hr⟩ := readable_returns s
    rw [hr, Lynx.Except.ok_bind]
    dsimp only
    exact ret_guard (by simp) (fun _ => by simp) (by simp)
  · simp

/-- One of the facts a functional-induction hypothesis conjoins. -/
macro "from_ih" ih:ident : tactic => `(tactic| first
  | exact $ih | exact $(ih).1 | exact $(ih).2 | exact $(ih).2.1 | exact $(ih).2.2
  | exact $(ih).2.2.1 | exact $(ih).2.2.2 | exact $(ih).2.2.2.1 | exact $(ih).2.2.2.2
  | exact $(ih).2.2.2.2.1 | exact $(ih).2.2.2.2.2)

/-- A clause of `lower/1` returns: each recursive call does, by `ih`. -/
macro "returns_clause" ih:ident : tactic => `(tactic| repeat' (first
  | exact returns_ok _
  | exact literal_returns _
  | exact opaque_returns _
  | (apply ret_bind (key_returns _))
  | (apply ret_bind; from_ih $ih)
  | intro _
  | split))

theorem lower_returns (x : Term) : Returns («lower/1» x) := by
  induction x using «lower/1».induct with
  | case1 m v ih =>
    rw [«lower/1».eq_def]
    simpa using ih
  | case2 x nb ih =>
    rw [«lower/1».eq_def]
    split
    · exact (nb _ _ rfl).elim
    · dsimp only
      split
      · refine ret_guard (atoms_returns _ _) (fun h => ?_) ?_
        · obtain ⟨s, rfl⟩ := atoms_true h
          exact variable_returns s _
        · split <;> (try injections) <;> (try injections) <;> (try subst_vars) <;> (try simp only at ih) <;>
            returns_clause ih
      · split <;> (try simp only at ih) <;> returns_clause ih

/-! What `raise_ast/2` builds lowers back. -/

theorem lower_integer (n : Int) :
    «lower/1» (.integer n) = .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .integer n]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»]

theorem lower_atom (s : String) :
    «lower/1» (.atom s) = .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .atom s]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»]

/-- `raise_ast/2`'s output, lowered: the term it was built from. -/
abbrev LowersTo (e : Term) (r : Term) : Prop :=
  «lower/1» r = .ok (.tuple #[.atom "ok", e])

/-- Lowers one built node, given what its children lower to. -/
macro "lower_node" : tactic => `(tactic| (
  try simp only [LowersTo] at *
  rw [«lower/1».eq_def]
  simp_all [Term.list, Erlang.erlang.«is_atom/1», Erlang.erlang.«is_integer/1», «key/1»,
    «literal/1», lower_integer, lower_atom]))

-- Each branch of the literal case uses only some of its simp lemmas.
set_option linter.unusedSimpArgs false in
theorem raise_ast_lowers (e : Term) :
    «printable?/1» e = .ok Term.true → ∀ m, ∃ r, «raise_ast/2» e m = .ok r ∧ LowersTo e r := by
  induction e using «printable?/1».induct with
  | case1 v =>
    intro h m
    simp [«printable?/1», Lynx.Except.orElse_eq_true, Term.true] at h
    cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»] at h <;>
      cases m <;>
      simp [«raise_ast/2», LowersTo, lower_integer, lower_atom, «literal/1»,
        Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»,
        Erlang.erlang.«integer_to_binary/1»] <;>
      lower_node
  | case2 n =>
    intro h m
    simp [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true] at h
    obtain ⟨h1, h2⟩ := h
    cases n <;> simp [Erlang.erlang.«is_atom/1»] at h1
    simp only [«raise_ast/2», Lynx.Except.pure_eq_ok, Except.ok.injEq, exists_eq_left']
    rw [LowersTo, «lower/1».eq_def]
    simp [Erlang.erlang.«is_atom/1», «variable/2», h2]
  | case3 o a b iha ihb =>
    intro h m
    simp [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true] at h
    obtain ⟨⟨ho, ha⟩, hb⟩ := h
    obtain ⟨ra, hra, hla⟩ := iha ha m
    obtain ⟨rb, hrb, hlb⟩ := ihb hb m
    have : o = .atom "add" ∨ o = .atom "sub" ∨ o = .atom "mul" ∨ o = .atom "eq" ∨
        o = .atom "ne" := by
      by_cases h1 : o = .atom "add"
      · exact .inl h1
      by_cases h2 : o = .atom "sub"
      · exact .inr (.inl h2)
      by_cases h3 : o = .atom "mul"
      · exact .inr (.inr (.inl h3))
      by_cases h4 : o = .atom "eq"
      · exact .inr (.inr (.inr (.inl h4)))
      exact .inr (.inr (.inr (.inr (ho h1 h2 h3 h4))))
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp only [«raise_ast/2», «symbol/1», hra, hrb, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
        Except.ok.injEq, exists_eq_left'] <;>
      lower_node
  | case4 a iha =>
    intro h m
    simp [«printable?/1»] at h
    obtain ⟨ra, hra, hla⟩ := iha h m
    simp only [«raise_ast/2», hra, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Except.ok.injEq,
      exists_eq_left']
    lower_node
  | case5 a b iha ihb | case6 a b iha ihb =>
    intro h m
    simp [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true] at h
    obtain ⟨ha, hb⟩ := h
    obtain ⟨ra, hra, hla⟩ := iha ha m
    obtain ⟨rb, hrb, hlb⟩ := ihb hb m
    simp only [«raise_ast/2», hra, hrb, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
      Except.ok.injEq, exists_eq_left']
    lower_node
  | case7 c t e ihc iht ihe =>
    intro h m
    simp [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    obtain ⟨rc, hrc, hlc⟩ := ihc hc m
    obtain ⟨rt, hrt, hlt⟩ := iht ht m
    obtain ⟨re, hre, hle⟩ := ihe he m
    -- An `else` of `nil` is raised as an `if` without one.
    by_cases hn : e = .tuple ⟨[.atom "lit", .atom "nil"]⟩
    · subst hn
      simp only [«raise_ast/2», hrc, hrt, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
        Except.ok.injEq, exists_eq_left']
      lower_node
    · simp only [«raise_ast/2», hn, hrc, hrt, hre, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
        Except.ok.injEq, exists_eq_left', not_false_eq_true, implies_true]
      lower_node
  | case8 x n1 n2 n3 n4 n5 n6 n7 =>
    intro h
    unfold «printable?/1» at h
    split at h
    all_goals first
      | exact (n1 _ rfl).elim | exact (n2 _ rfl).elim | exact (n3 _ _ _ rfl).elim
      | exact (n4 _ rfl).elim | exact (n5 _ _ rfl).elim | exact (n6 _ _ rfl).elim
      | exact (n7 _ _ _ rfl).elim
      | simp [Term.true] at h

/-! `reuse/2` never raises on a printable term. -/

theorem kept_returns (e o b : Term) : Returns («kept/3» e o b) := by
  unfold «kept/3»
  obtain ⟨r, hr⟩ := lower_returns o
  rw [hr, Lynx.Except.ok_bind]
  dsimp only
  split
  · exact ret_guard (by simp [Erlang.erlang.«=:=/2»]) (fun _ => by simp) (by simp)
  · simp

theorem line_of_returns (m : Term) : Returns («line_of/1» m) := by
  induction m using «line_of/1».induct <;> rw [«line_of/1».eq_def] <;> split
  all_goals first
    | (simp; done)
    | (rename_i hne heq; injection heq with h1 h2; exact (hne _ h1.symm).elim)
    | (rename_i heq; injection heq with h1 h2; subst h2; assumption)
    | (rename_i hne; exact (hne _ _ rfl).elim)

theorem line_returns (o : Term) : Returns («line/1» o) := by
  unfold «line/1»
  split
  · exact line_of_returns _
  · simp

theorem raise_ast_returns {e : Term} (h : «printable?/1» e = .ok Term.true) (m : Term) :
    Returns («raise_ast/2» e m) := by
  obtain ⟨r, hr, -⟩ := raise_ast_lowers e h m
  exact ⟨r, hr⟩

/-- A clause of `reuse/2` returns: each recursive call does, by an
induction hypothesis whose premise `printable?/1` gives. -/
macro "reuse_clause" : tactic => `(tactic| repeat' (first
  | exact returns_ok _
  | exact kept_returns _ _ _
  | (apply ret_bind (key_returns _))
  | (apply ret_bind (line_returns _))
  | (apply ret_bind; apply_assumption; simp_all [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true])
  | (apply ret_bind)
  | intro _
  | split))

theorem reuse_returns (e o : Term) :
    «printable?/1» e = .ok Term.true → Returns («reuse/2» e o) := by
  induction e, o using «reuse/2».induct
  all_goals intro h
  -- A clause that an earlier one overlaps carries the earlier one's
  -- pattern, negated, as a premise.
  case case13 =>
    rw [«reuse/2».eq_15]
    · reuse_clause
    all_goals assumption
  case case14 _ _ _ _ _ _ _ _ _ hne _ _ _ =>
    rw [«reuse/2».eq_16]
    · clear hne
      reuse_clause
    · exact hne
  case case15 =>
    rw [«reuse/2».eq_17]
    · exact ret_bind (line_returns _) fun l =>
        ret_bind (raise_ast_returns h l) fun _ => kept_returns _ _ _
    all_goals assumption
  case case1 => rw [«reuse/2».eq_1]; reuse_clause
  case case2 => rw [«reuse/2».eq_2]; reuse_clause
  case case3 => rw [«reuse/2».eq_3]; reuse_clause
  case case4 => rw [«reuse/2».eq_4]; reuse_clause
  case case5 => rw [«reuse/2».eq_5]; reuse_clause
  case case6 => rw [«reuse/2».eq_6]; reuse_clause
  case case7 => rw [«reuse/2».eq_7]; reuse_clause
  case case8 => rw [«reuse/2».eq_8]; reuse_clause
  case case9 => rw [«reuse/2».eq_9]; reuse_clause
  -- One clause, three equations: Lean splits the clause's own `case` on
  -- the condition and the `else`.
  case case10 c t el md oc k1 v1 k2 v2 inner_ih _ _ _ _ =>
    by_cases hel : el = .tuple ⟨[.atom "lit", .atom "nil"]⟩
    · subst hel
      by_cases hc : ∃ inner, c = .tuple ⟨[.atom "not", inner]⟩
      · obtain ⟨inner, rfl⟩ := hc
        rw [«reuse/2».eq_10]
        reuse_clause
      · rw [«reuse/2».eq_11 _ _ _ _ _ _ _ _ (fun inner e => hc ⟨inner, e⟩)]
        clear inner_ih hc
        reuse_clause
    · rw [«reuse/2».eq_12 _ _ _ _ _ _ _ _ _ hel (fun _ _ e => hel e)]
      clear inner_ih hel
      reuse_clause
  case case11 => rw [«reuse/2».eq_13]; reuse_clause
  case case12 => rw [«reuse/2».eq_14]; reuse_clause

/-- `respell/2` prints a `cond` of one condition as an `if`, reusing
its parts, and leaves everything else to `reuse/2`. -/
theorem respell_returns (e o : Term) (h : «printable?/1» e = .ok Term.true) :
    Returns («respell/2» e o) := by
  unfold «respell/2»
  split
  · repeat' (first
      | exact returns_ok _
      | (apply ret_bind; apply reuse_returns; simp_all [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true])
      | (apply ret_bind)
      | intro _
      | split)
  · exact reuse_returns _ _ h

/-! What each form lowers to. -/

/-- A key `key?/2` admits, written plainly or wrapped, is one `key/1`
reads as that name. -/
theorem key_of {k : Term} {n : String} (h : «key?/2» k (.atom n) = .ok Term.true) :
    «key/1» k = .ok (.atom n) := by
  by_cases hk : k = .atom n
  · subst hk
    simp [«key/1»]
  · simp only [«key?/2», Erlang.erlang.«=:=/2», Term.equalExact_eq_decide,
      Term.compareExact_eq_atom, hk, decide_false, Bool.false_eq_true, ite_false] at h
    simp only [Term.false, Lynx.Except.orElse_false] at h
    split at h
    · next m x =>
      simp only [Lynx.Except.guard_eq, Erlang.erlang.«=:=/2», Term.equalExact_eq_decide,
        Term.compareExact_eq_atom] at h
      by_cases hx : x = .atom n
      · subst hx
        simp [«key/1»]
      · simp [hx] at h
    · simp at h

/-- Lowers a form's node, given what its parts lower to. -/
macro "shape_node" : tactic => `(tactic| (
  split
  · try simp only [pure, Except.pure, «binary/3», bind, Except.bind]
    rw [«lower/1».eq_def]
    simp_all [Term.list, Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2»]
  · rfl))

theorem if_then_shape (c t md kd : Term)
    (requires : «if_then_shape:requires/4» c t md kd = .ok Term.true) :
    «if_then_shape:ensures/4» c t md kd = .ok Term.true := by
  have hk := key_of requires
  obtain ⟨lc, hc⟩ := lower_returns c
  obtain ⟨lt, ht⟩ := lower_returns t
  simp only [«if_then_shape:ensures/4», «if_then_lowers?/4», hc, ht, bind, Except.bind]
  shape_node

theorem if_else_shape (c t e md kd ke : Term)
    (requires : «if_else_shape:requires/6» c t e md kd ke = .ok Term.true) :
    «if_else_shape:ensures/6» c t e md kd ke = .ok Term.true := by
  obtain ⟨hd, hel⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  have hkd := key_of hd
  have hke := key_of hel
  obtain ⟨lc, hc⟩ := lower_returns c
  obtain ⟨lt, ht⟩ := lower_returns t
  obtain ⟨le, he⟩ := lower_returns e
  simp only [«if_else_shape:ensures/6», «if_else_lowers?/6», hc, ht, he, bind, Except.bind]
  shape_node

theorem unless_then_shape (c t md kd : Term)
    (requires : «unless_then_shape:requires/4» c t md kd = .ok Term.true) :
    «unless_then_shape:ensures/4» c t md kd = .ok Term.true := by
  have hk := key_of requires
  obtain ⟨lc, hc⟩ := lower_returns c
  obtain ⟨lt, ht⟩ := lower_returns t
  simp only [«unless_then_shape:ensures/4», «unless_then_lowers?/4», hc, ht, bind, Except.bind]
  shape_node

theorem unless_else_shape (c t e md kd ke : Term)
    (requires : «unless_else_shape:requires/6» c t e md kd ke = .ok Term.true) :
    «unless_else_shape:ensures/6» c t e md kd ke = .ok Term.true := by
  obtain ⟨hd, hel⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  have hkd := key_of hd
  have hke := key_of hel
  obtain ⟨lc, hc⟩ := lower_returns c
  obtain ⟨lt, ht⟩ := lower_returns t
  obtain ⟨le, he⟩ := lower_returns e
  simp only [«unless_else_shape:ensures/6», «unless_else_lowers?/6», hc, ht, he, bind,
    Except.bind]
  shape_node

theorem cond_shape (c t e md m1 m2 kd last : Term)
    (requires : «cond_shape:requires/8» c t e md m1 m2 kd last = .ok Term.true) :
    «cond_shape:ensures/8» c t e md m1 m2 kd last = .ok Term.true := by
  obtain ⟨hd, hl⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  have hkd := key_of hd
  have hkl := key_of hl
  obtain ⟨lc, hc⟩ := lower_returns c
  obtain ⟨lt, ht⟩ := lower_returns t
  obtain ⟨le, he⟩ := lower_returns e
  simp only [«cond_shape:ensures/8», «cond_lowers?/8», hc, ht, he, bind, Except.bind]
  shape_node

theorem not_shape (a md : Term) : «not_shape:ensures/2» a md = .ok Term.true := by
  obtain ⟨la, ha⟩ := lower_returns a
  simp only [«not_shape:ensures/2», «not_lowers?/2», ha, bind, Except.bind]
  shape_node

theorem binary_shape (form a b md : Term)
    (requires : «binary_shape:requires/4» form a b md = .ok Term.true) :
    «binary_shape:ensures/4» form a b md = .ok Term.true := by
  have hf := requires
  simp only [«binary_shape:requires/4», Term.isMember, Term.equalExact_eq_decide,
    Term.compareExact_eq_atom] at hf
  obtain ⟨la, ha⟩ := lower_returns a
  obtain ⟨lb, hb⟩ := lower_returns b
  by_cases h1 : form = .atom "&&"
  · subst h1
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h2 : form = .atom "||"
  · subst h2
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h3 : form = .atom "+"
  · subst h3
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h4 : form = .atom "-"
  · subst h4
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h5 : form = .atom "*"
  · subst h5
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h6 : form = .atom "=="
  · subst h6
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  by_cases h7 : form = .atom "!="
  · subst h7
    simp only [«binary_shape:ensures/4», «binary_lowers?/4», ha, hb, bind, Except.bind]
    shape_node
  exfalso
  simp [h1, h2, h3, h4, h5, h6, h7] at hf

/-! The leaves: literals and variables. -/

theorem lower_block (md v : Term) :
    «lower/1» (.tuple #[.atom "__block__", md, Term.list [v]]) = «lower/1» v := by
  rw [«lower/1».eq_def]
  simp [Term.list]

theorem literal_shape (v md : Term)
    (requires : «literal_shape:requires/2» v md = .ok Term.true) :
    «literal_shape:ensures/2» v md = .ok Term.true := by
  simp only [«literal_shape:requires/2»] at requires
  simp only [«literal_shape:ensures/2», «literal_lowers?/2»]
  rw [lower_block]
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»] at requires <;>
    simp [lower_integer, lower_atom, Erlang.erlang.«=:=/2»]

theorem lower_variable (s c : String) (md : Term) :
    «lower/1» (.tuple #[.atom s, md, .atom c]) = «variable/2» (.atom s) (.atom c) := by
  rw [«lower/1».eq_def]
  simp [Erlang.erlang.«is_atom/1»]

theorem variable_shape (n md ctx : Term)
    (requires : «variable_shape:requires/3» n md ctx = .ok Term.true) :
    «variable_shape:ensures/3» n md ctx = .ok Term.true := by
  obtain ⟨s, rfl⟩ := atoms_true requires
  obtain ⟨c, rfl⟩ : ∃ c, ctx = .atom c := by
    cases ctx <;> simp [«variable_shape:requires/3», Erlang.erlang.«is_atom/1»] at requires ⊢
  simp only [«variable_shape:ensures/3», «variable_lowers?/3», lower_variable]
  rcases readable_bool s with hr | hr <;> by_cases hc : c = "nil" <;>
    simp [hr, hc, «variable/2», Erlang.erlang.«=:=/2», Term.isMember]

/-! Code that lowers binds nothing. -/

theorem matches_atom (s : String) : «matches?/1» (.atom s) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all [Term.false])

theorem matches_integer (n : Int) : «matches?/1» (.integer n) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all [Term.false])

theorem matches_nil : «matches?/1» .nil = .ok Term.false := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all [Term.false])

theorem matches_cons (a b : Term) :
    «matches?/1» (.cons a b) = Lynx.Except.orElse («matches?/1» a) («matches?/1» b) true := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

theorem matches_pair (a b : Term) :
    «matches?/1» (.tuple ⟨[a, b]⟩) = Lynx.Except.orElse («matches?/1» a) («matches?/1» b) true := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

/-- A node whose form is not a match's is a match only where its
arguments hold one. -/
theorem matches_node {s : String} (hs : s ≠ "=") (md args : Term) :
    «matches?/1» (.tuple ⟨[.atom s, md, args]⟩) = «matches?/1» args := by
  rw [«matches?/1».eq_def]
  split <;> rename_i heq <;>
    (try simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, reduceCtorEq]
      at heq) <;>
    (try obtain ⟨h1, h2, h3⟩ := heq) <;> (try subst_vars) <;>
    simp_all [matches_atom, Term.false]

/-- A variable, its name and context atoms, holds no match. -/
theorem matches_variable (s c : String) (md : Term) :
    «matches?/1» (.tuple ⟨[.atom s, md, .atom c]⟩) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  split <;> rename_i heq <;>
    (try simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, reduceCtorEq]
      at heq) <;>
    (try obtain ⟨h1, h2, h3⟩ := heq) <;> (try subst_vars) <;>
    simp_all [matches_atom, Term.false]

theorem orElse_false_both {a b : Except Exception Term} (ha : IsBool a)
    (h : Lynx.Except.orElse a b true = .ok Term.false) : a = .ok Term.false ∧ b = .ok Term.false := by
  rcases ha with rfl | rfl <;> simp_all [Term.false]

/-- Where `binds?/1` finds no match, `matches?/1` finds none: it looks
for fewer, only those with two operands. -/
theorem matches_of_binds (x : Term) (h : «binds?/1» x = .ok Term.false) :
    «matches?/1» x = .ok Term.false := by
  induction x using «binds?/1».induct with
  | case1 => simp [«binds?/1», Term.false] at h
  | case2 form md args nq ihf iha =>
    have e : «binds?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («binds?/1» form) («binds?/1» args) true := by
      rw [«binds?/1».eq_def]
      split <;> simp_all
    rw [e] at h
    obtain ⟨hf, ha⟩ := orElse_false_both (binds_bool form) h
    have e' : «matches?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («matches?/1» form) («matches?/1» args) true := by
      rw [«matches?/1».eq_def]
      split <;> simp_all
    rw [e', ihf hf, iha ha]
    simp [Term.false]
  | case3 a b iha ihb =>
    simp only [«binds?/1»] at h
    obtain ⟨h1, h2⟩ := orElse_false_both (binds_bool a) h
    rw [matches_pair, iha h1, ihb h2]
    simp [Term.false]
  | case4 a b iha ihb =>
    simp only [«binds?/1»] at h
    obtain ⟨h1, h2⟩ := orElse_false_both (binds_bool a) h
    rw [matches_cons, iha h1, ihb h2]
    simp [Term.false]
  | case5 x n1 n2 n3 n4 =>
    rw [«matches?/1».eq_def]
    split <;> simp_all

theorem opaque_ok {x t : Term} (h : «opaque/1» x = .ok (.tuple #[.atom "ok", t])) :
    «matches?/1» x = .ok Term.false := by
  unfold «opaque/1» at h
  rcases binds_bool x with hb | hb
  · simp [hb] at h
  · exact matches_of_binds x hb

theorem literal_ok {x t : Term} (h : «literal/1» x = .ok (.tuple #[.atom "ok", t])) :
    «matches?/1» x = .ok Term.false := by
  unfold «literal/1» at h
  cases x <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»] at h <;>
    first | exact opaque_ok h | exact matches_atom _ | exact matches_integer _

/-- A key `lower/1` reads holds no match. -/
theorem key_ok {k : Term} {n : String} (h : «key/1» k = .ok (.atom n)) :
    «matches?/1» k = .ok Term.false := by
  unfold «key/1» at h
  split at h
  · simp at h
    subst h
    rw [matches_node (by decide), matches_cons, matches_atom, matches_nil]
    simp [Term.false]
  · simp at h
    subst h
    exact matches_atom _

theorem key_do {k : Term} (h : «key/1» k = .ok (.atom "do")) : «matches?/1» k = .ok Term.false :=
  key_ok h

theorem key_else {k : Term} (h : «key/1» k = .ok (.atom "else")) :
    «matches?/1» k = .ok Term.false :=
  key_ok h

theorem key_true {k : Term} (h : «key/1» k = .ok (.atom "true")) :
    «matches?/1» k = .ok Term.false :=
  key_ok h

theorem atoms_both {x y : Term}
    (h : Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» x) (Erlang.erlang.«is_atom/1» y) =
      .ok (.atom "true")) : (∃ s, x = .atom s) ∧ ∃ c, y = .atom c := by
  cases x <;> cases y <;> simp [Erlang.erlang.«is_atom/1»] at h ⊢

/-- A clause of `lower/1` that returned: each part it lowered returned
too, and by `ih` holds no match; a part read as a key holds none either. -/
macro "no_match_clause" h:ident : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact opaque_ok $h
    | exact literal_ok $h
    | (simp at $h:ident; done)
    | (simp_all [matches_node, matches_cons, matches_pair, matches_nil, matches_atom, key_do, key_else,
        key_true, Term.false])))

theorem lower_block' (md v : Term) :
    «lower/1» (.tuple ⟨[.atom "__block__", md, .cons v .nil]⟩) = «lower/1» v := by
  rw [«lower/1».eq_def]
  all_goals first | rfl | simp

theorem lower_binds_nothing (x : Term) :
    (∃ t, «lower/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) → «matches?/1» x = .ok Term.false := by
  induction x using «lower/1».induct with
  | case1 m v ih =>
    rintro ⟨t, h⟩
    rw [lower_block'] at h
    rw [matches_node (by decide), matches_cons, ih ⟨t, h⟩, matches_nil]
    simp [Term.false]
  | case2 x nb ih =>
    rintro ⟨t, h⟩
    rw [«lower/1».eq_def] at h
    split at h
    · exact (nb _ _ rfl).elim
    · dsimp only at h
      split at h
      · next n md c _ =>
        obtain ⟨v, hv⟩ := atoms_returns n c
        rw [hv, Lynx.Except.guard_ok] at h
        split at h
        · obtain ⟨⟨s, rfl⟩, ⟨c', rfl⟩⟩ := atoms_both hv
          exact matches_variable s c' md
        · clear hv
          try dsimp only at h
          split at h <;> (try injections) <;> (try injections) <;> (try subst_vars) <;>
            (try simp only at ih) <;> no_match_clause h
      · try dsimp only at h
        split at h <;> (try subst_vars) <;> (try simp only at ih) <;> no_match_clause h

theorem binds_nothing (code : Term) : «binds_nothing:ensures/1» code = .ok Term.true := by
  simp only [«binds_nothing:ensures/1», «binds_nothing?/1»]
  obtain ⟨r, hr⟩ := lower_returns code
  rw [hr, Lynx.Except.ok_bind]
  split
  · next t =>
    rw [lower_binds_nothing code ⟨t, hr⟩]
    simp [Erlang.erlang.«not/1», Term.false, Term.true]
  · rfl

/-! The law. -/

theorem raise_lowers (e o : Term) (h : «printable?/1» e = .ok Term.true) :
    «raise_lowers:ensures/2» e o = .ok Term.true := by
  obtain ⟨c, hc⟩ := respell_returns e o h
  obtain ⟨l, hl⟩ := lower_returns c
  obtain ⟨r, hr, hlr⟩ := raise_ast_lowers e h .nil
  simp only [«raise_lowers:ensures/2», «raise_like/2», hc, hl, Lynx.Except.ok_bind]
  by_cases same : Erlang.erlang.«=:=/2» l (.tuple #[.atom "ok", e]) = .ok (.atom "true")
  · simp [same, hl]
  · have false_ : Erlang.erlang.«=:=/2» l (.tuple #[.atom "ok", e]) = .ok (.atom "false") := by
      revert same
      simp only [Erlang.erlang.«=:=/2»]
      split <;> simp
    simp only [LowersTo] at hlr
    rw [false_]
    simp [hr, hlr, Erlang.erlang.«=:=/2»]
