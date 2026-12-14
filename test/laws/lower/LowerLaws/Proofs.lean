module

public import Elixir.Burnish.Lower
public import Elixir.Burnish.LowerLawsTest
public import Lowering
public import Terms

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
open Lowering

/-! What `raise_ast/2` builds lowers back. -/

theorem lower_integer (n : Int) :
    «lower/1» (.integer n) = .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .integer n]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»]

theorem lower_atom (s : String) :
    «lower/1» (.atom s) = .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .atom s]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»]

theorem lower_binary (b : ByteArray) (vd : Term.Bitstring.Valid b 0) :
    «lower/1» (.bitstring b 0 vd) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .bitstring b 0 vd]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»,
    Erlang.erlang.«is_binary/1»]

theorem lower_nil :
    «lower/1» .nil = .ok (.tuple #[.atom "ok", .tuple #[.atom "lit", .nil]]) := by
  rw [«lower/1».eq_def]
  simp [«literal/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»,
    Erlang.erlang.«is_binary/1», Erlang.erlang.«=:=/2»]

/-- A value `is_binary/1` accepts is a bitstring of whole bytes. -/
theorem binary_of {x : Term} (h : Erlang.erlang.«is_binary/1» x = .ok Term.true) :
    ∃ b vd, x = .bitstring b 0 vd := by
  unfold Erlang.erlang.«is_binary/1» at h
  split at h
  · exact ⟨_, _, rfl⟩
  · simp [Term.true, Term.false] at h

/-- `raise_ast/2`'s output, lowered: the term it was built from. -/
abbrev LowersTo (e : Term) (r : Term) : Prop :=
  «lower/1» r = .ok (.tuple #[.atom "ok", e])

/-- Lowers one built node, given what its children lower to. -/
macro "lower_node" : tactic => `(tactic| (
  try simp only [LowersTo] at *
  rw [«lower/1».eq_def]
  simp_all [Term.list, Erlang.erlang.«is_atom/1», Erlang.erlang.«is_integer/1», «key/1»,
    «literal/1», lower_integer, lower_atom, lower_binary, lower_nil, scope_ok,
    Erlang.erlang.«=:=/2»]))

-- Each branch of the literal case uses only some of its simp lemmas.
-- The literal case, of five kinds of literal, takes more than Lean's
-- default budget.
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem raise_ast_lowers (e : Term) :
    «printable?/1» e = .ok Term.true → ∀ m, ∃ r, «raise_ast/2» e m = .ok r ∧ LowersTo e r := by
  induction e using «printable?/1».induct with
  | case1 v =>
    intro h m
    simp [«printable?/1», Lynx.Except.orElse_eq_true, Term.true] at h
    by_cases hb : Erlang.erlang.«is_binary/1» v = .ok Term.true
    · obtain ⟨b, vd, rfl⟩ := binary_of hb
      cases m <;> simp [«raise_ast/2», LowersTo, lower_binary] <;> lower_node
    cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», hb,
        Erlang.erlang.«=:=/2»] at h <;>
      cases m <;>
      simp [«raise_ast/2», LowersTo, lower_integer, lower_atom, lower_nil, «literal/1»,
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
        o = .atom "ne" ∨ o = .atom "lt" ∨ o = .atom "gt" ∨ o = .atom "le" ∨
        o = .atom "ge" := by
      by_cases h1 : o = .atom "add"; · exact .inl h1
      by_cases h2 : o = .atom "sub"; · exact .inr (.inl h2)
      by_cases h3 : o = .atom "mul"; · exact .inr (.inr (.inl h3))
      by_cases h4 : o = .atom "eq"; · exact .inr (.inr (.inr (.inl h4)))
      by_cases h5 : o = .atom "ne"; · exact .inr (.inr (.inr (.inr (.inl h5))))
      by_cases h6 : o = .atom "lt"; · exact .inr (.inr (.inr (.inr (.inr (.inl h6)))))
      by_cases h7 : o = .atom "gt"; · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h7))))))
      by_cases h8 : o = .atom "le"
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h8)))))))
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ho h1 h2 h3 h4 h5 h6 h7 h8))))))))
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    rw [«printable?/1».eq_8 _ n1 n2 n3 n4 n5 n6 n7] at h
    simp [Term.true] at h

/-! `reuse/2` never raises on a printable term. -/

theorem bare_returns (a : Term) : Returns («bare/1» a) := by
  induction a using «bare/1».induct <;> rw [«bare/1».eq_def] <;> split <;> simp_all

/-- Printing a kept term as the original, or as the call it lowered to. -/
theorem respelled_returns (e o : Term) : Returns («respelled/2» e o) := by
  unfold «respelled/2»
  split
  · obtain ⟨b, hb⟩ := bare_returns o
    simp only [hb, Erlang.erlang.«=:=/2», bind, Except.bind]
    split <;> rename_i h <;> try simp
    split at * <;> simp_all [Term.true, Term.false]
  · simp

theorem kept_returns (e o b : Term) : Returns («kept/3» e o b) := by
  unfold «kept/3»
  obtain ⟨r, hr⟩ := lower_returns o
  rw [hr, Lynx.Except.ok_bind]
  dsimp only
  split
  · exact ret_guard (by simp [Erlang.erlang.«=:=/2»]) (fun _ => respelled_returns _ _) (by simp)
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

/-! A term the rewrite moved is looked up in the original. -/

/-- Whether a part lowers to the term: `=:=/2` gives a boolean. -/
theorem found_test {l e : Term} {kt kf : Except Exception Term}
    (ht : Returns kt) (hf : Returns kf) :
    Returns (Erlang.erlang.«=:=/2» l e >>= fun x =>
      match x with
      | .atom "true" => kt
      | .atom "false" => kf
      | other => Except.error (Exception.error (.tuple #[.atom "case_clause", other]))) := by
  simp only [Erlang.erlang.«=:=/2»]
  split <;> simpa

theorem found_returns (e a b : Term) : Returns («found/3» e a b) := by
  induction a, b using «found/3».induct with
  | case1 b f m args ih =>
    rw [«found/3».eq_1]
    exact ret_bind (lower_returns _) fun _ => found_test (respelled_returns _ _) ih
  | case2 b x rest ih1 ih2 =>
    rw [«found/3».eq_2]
    exact ret_bind ih1 fun r => by split <;> first | exact ih2 | exact returns_ok _
  | case3 b x y ih1 ih2 =>
    rw [«found/3».eq_3]
    exact ret_bind ih1 fun r => by split <;> first | exact ih2 | exact returns_ok _
  | case4 b x n1 n2 n3 =>
    rw [«found/3».eq_4 _ _ _ n1 n2 n3]
    exact ret_bind (lower_returns _) fun _ => found_test (respelled_returns _ _) (returns_ok _)


/-- A printable term's parts are printable. -/
macro "printable_parts" : tactic => `(tactic|
  simp [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true] at *)

/-- A term the rewrite moved or built anew: each case looks for it in
the original, around operands printed the same way. -/
theorem moved_returns (e o : Term) :
    «printable?/1» e = .ok Term.true → Returns («moved/2» e o) := by
  induction e using «moved/2».induct with
  | case1 op a b iha ihb =>
    intro h
    printable_parts
    obtain ⟨⟨ho, ha⟩, hb⟩ := h
    rw [«moved/2».eq_1]
    have hs : Returns («symbol/1» op) := by
      unfold «symbol/1»
      split <;> simp_all
    exact ret_bind hs fun _ => ret_bind (line_returns _) fun _ =>
      ret_bind (iha ha) fun _ => ret_bind (ihb hb) fun _ => found_returns _ _ _
  | case2 a iha =>
    intro h
    printable_parts
    rw [«moved/2».eq_2]
    exact ret_bind (line_returns _) fun _ => ret_bind (iha h) fun _ => found_returns _ _ _
  | case3 a b iha ihb | case4 a b iha ihb =>
    intro h
    printable_parts
    obtain ⟨ha, hb⟩ := h
    first | rw [«moved/2».eq_3] | rw [«moved/2».eq_4]
    exact ret_bind (line_returns _) fun _ =>
      ret_bind (iha ha) fun _ => ret_bind (ihb hb) fun _ => found_returns _ _ _
  | case5 c t ihc iht =>
    intro h
    printable_parts
    obtain ⟨hc, ht⟩ := h
    rw [«moved/2».eq_5]
    exact ret_bind (line_returns _) fun _ =>
      ret_bind (ihc hc) fun _ => ret_bind (iht ht) fun _ => found_returns _ _ _
  | case6 c t el hel ihc iht ihe =>
    intro h
    printable_parts
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    rw [«moved/2».eq_6 _ _ _ _ hel]
    exact ret_bind (line_returns _) fun _ => ret_bind (ihc hc) fun _ =>
      ret_bind (iht ht) fun _ => ret_bind (ihe he) fun _ => found_returns _ _ _
  | case7 | case8 | case9 | case10 =>
    -- A `case`, a clause or a failure is not printable.
    intro h
    printable_parts
  | case11 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 =>
    intro h
    rw [«moved/2».eq_11 _ _ n1 n2 n3 n4 n5 n6 n7 n8 n9 n10]
    exact ret_bind (line_returns _) fun _ => ret_bind (raise_ast_returns h _) fun _ =>
      found_returns _ _ _

/-- Whether `reuse/2` keeps the original's operator: a test that returns. -/
theorem keeps_returns (op l s a : Term) : Returns («keeps?/4» op l s a) := by
  unfold «keeps?/4»
  simp only [Erlang.erlang.«=:=/2»]
  split
  all_goals simp [Term.isMember, Term.true, Term.false]
  split
  · exact boolean_returns a
  · simp

/-- A clause of `reuse/2` returns: each recursive call does, by an
induction hypothesis whose premise `printable?/1` gives. -/
macro "reuse_clause" : tactic => `(tactic| repeat' (first
  | exact returns_ok _
  | (apply ret_bind (keeps_returns _ _ _ _))
  | exact kept_returns _ _ _
  | exact moved_returns _ _ (by assumption)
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
  case case17 =>
    rw [«reuse/2».eq_19]
    · reuse_clause
    all_goals assumption
  case case18 _ _ _ _ _ _ _ _ _ hne _ _ _ =>
    rw [«reuse/2».eq_20]
    · clear hne
      reuse_clause
    · exact hne
  case case19 =>
    rw [«reuse/2».eq_21]
    · exact moved_returns _ _ h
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
  case case10 => rw [«reuse/2».eq_10]; reuse_clause
  case case11 => rw [«reuse/2».eq_11]; reuse_clause
  case case12 => rw [«reuse/2».eq_12]; reuse_clause
  case case13 => rw [«reuse/2».eq_13]; reuse_clause
  -- One clause, three equations: Lean splits the clause's own `case` on
  -- the condition and the `else`.
  case case14 c t el md oc k1 v1 k2 v2 inner_ih _ _ _ _ =>
    by_cases hel : el = .tuple ⟨[.atom "lit", .atom "nil"]⟩
    · subst hel
      by_cases hc : ∃ inner, c = .tuple ⟨[.atom "not", inner]⟩
      · obtain ⟨inner, rfl⟩ := hc
        rw [«reuse/2».eq_14]
        reuse_clause
      · rw [«reuse/2».eq_15 _ _ _ _ _ _ _ _ (fun inner e => hc ⟨inner, e⟩)]
        clear inner_ih hc
        reuse_clause
    · rw [«reuse/2».eq_16 _ _ _ _ _ _ _ _ _ hel (fun _ _ e => hel e)]
      clear inner_ih hel
      reuse_clause
  case case15 => rw [«reuse/2».eq_17]; reuse_clause
  case case16 => rw [«reuse/2».eq_18]; reuse_clause

/-- What a printable comparison compares is printable. -/
theorem printable_op_left {op a b : Term}
    (h : «printable?/1» (.tuple ⟨[.atom "op", op, a, b]⟩) = .ok Term.true) :
    «printable?/1» a = .ok Term.true := by
  rw [«printable?/1».eq_def] at h
  simp only at h
  first
    | exact ((Lynx.Except.andAlso_eq_true _ _ _).mp ((Lynx.Except.andAlso_eq_true _ _ _).mp h).2).1
    | exact ((Lynx.Except.andAlso_eq_true _ _ _).mp ((Lynx.Except.andAlso_eq_true _ _ _).mp h).1).2

/-- A printable `if`'s condition is printable. -/
theorem printable_if_cond {c t e : Term}
    (h : «printable?/1» (.tuple ⟨[.atom "if", c, t, e]⟩) = .ok Term.true) :
    «printable?/1» c = .ok Term.true := by
  rw [«printable?/1».eq_def] at h
  simp only at h
  first
    | exact ((Lynx.Except.andAlso_eq_true _ _ _).mp h).1
    | exact ((Lynx.Except.andAlso_eq_true _ _ _).mp ((Lynx.Except.andAlso_eq_true _ _ _).mp h).1).1

/-- `chain/3` prints an `if` chain as a `cond`'s clauses: the original's
where they lower as before, and otherwise each part as `moved/2` prints
it. -/
theorem chain_returns (e cl o : Term) :
    «printable?/1» e = .ok Term.true → Returns («chain/3» e cl o) := by
  induction e, cl using «chain/3».induct with
  | case1 c t el m oc ot rest ih =>
    intro h
    have hc := printable_if_cond h
    printable_parts
    obtain ⟨⟨_, ht⟩, he⟩ := h
    rw [«chain/3».eq_1]
    exact ret_bind (moved_returns _ _ hc) fun _ => ret_bind (kept_returns _ _ _) fun _ =>
      ret_bind (moved_returns _ _ ht) fun _ => ret_bind (kept_returns _ _ _) fun _ =>
      ret_bind (returns_ok _) fun _ => ret_bind (ih he) fun _ => returns_ok _
  | case2 c t el cl n ih =>
    intro h
    have hc := printable_if_cond h
    printable_parts
    obtain ⟨⟨_, ht⟩, he⟩ := h
    rw [«chain/3».eq_2 _ _ _ _ _ n]
    exact ret_bind (line_returns _) fun _ => ret_bind (moved_returns _ _ hc) fun _ =>
      ret_bind (moved_returns _ _ ht) fun _ => ret_bind (ih he) fun _ => returns_ok _
  | case3 e m last oe n =>
    intro h
    rw [«chain/3».eq_3 _ _ _ _ _ n]
    exact ret_bind (moved_returns _ _ h) fun _ => ret_bind (kept_returns _ _ _) fun _ =>
      returns_ok _
  | case4 e cl n1 n2 n3 =>
    intro h
    rw [«chain/3».eq_4]
    · exact ret_bind (line_returns _) fun _ => ret_bind (moved_returns _ _ h) fun _ => returns_ok _
    all_goals assumption

-- Each branch of `respell/2`'s case, more than Lean's default budget.
set_option maxHeartbeats 800000 in
/-- `respell/2` prints a `cond` of one condition as an `if`, one of
more as a `cond`, and a `case` on a boolean as a `case`, reusing their
parts, and leaves everything else to `reuse/2`. -/
theorem respell_returns (e o : Term) (h : «printable?/1» e = .ok Term.true) :
    Returns («respell/2» e o) := by
  unfold «respell/2»
  split
  case h_2 => exact ret_bind (chain_returns _ _ _ h) fun _ => returns_ok _
  case h_4 => exact reuse_returns _ _ h
  all_goals repeat' (first
    | exact returns_ok _
    | exact reuse_returns _ _ h
    | (apply ret_bind (reuse_returns _ _ (printable_op_left (by subst_vars; exact printable_if_cond h))))
    | (apply ret_bind (key_returns _))
    | (apply ret_guard (by simp [Erlang.erlang.«=:=/2»]))
    | (apply ret_guard (by unfold Erlang.erlang.«is_boolean/1»; split <;> simp))
    | (apply ret_bind; apply reuse_returns; subst_vars; simp_all [«printable?/1», Lynx.Except.andAlso_eq_true, Term.true])
    | (apply ret_bind)
    | intro _
    | dsimp only
    | split)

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

/-- And for a string's key. -/
theorem key_of_binary {k : Term} {b : ByteArray} {vd : Term.Bitstring.Valid b 0}
    (h : «key?/2» k (.bitstring b 0 vd) = .ok Term.true) :
    «key/1» k = .ok (.bitstring b 0 vd) := by
  by_cases hk : k = .bitstring b 0 vd
  · subst hk
    simp [«key/1»]
  · simp only [«key?/2», Erlang.erlang.«=:=/2», Term.equalExact_eq_decide,
      Terms.compareExact_eq_bitstring, hk, decide_false, Bool.false_eq_true, ite_false] at h
    simp only [Term.false, Lynx.Except.orElse_false] at h
    split at h
    · next m x =>
      simp only [Lynx.Except.guard_eq] at h
      by_cases hx : x = .bitstring b 0 vd
      · subst hx
        simp [«key/1»]
      · simp [hx, Terms.compareExact_eq_bitstring] at h
    · simp at h

theorem key_of_nil {k : Term} (h : «key?/2» k .nil = .ok Term.true) :
    «key/1» k = .ok .nil := by
  by_cases hk : k = .nil
  · subst hk
    simp [«key/1»]
  · simp only [«key?/2», Erlang.erlang.«=:=/2», Term.equalExact_eq_decide,
      Term.compareExact_eq_nil, hk, decide_false, Bool.false_eq_true, ite_false] at h
    simp only [Term.false, Lynx.Except.orElse_false] at h
    split at h
    · next m x =>
      simp only [Lynx.Except.guard_eq, Erlang.erlang.«=:=/2», Term.equalExact_eq_decide,
        Term.compareExact_eq_nil] at h
      by_cases hx : x = .nil
      · subst hx
        simp [«key/1»]
      · simp [hx] at h
    · simp at h

/-- Lowers a form's node, given what its parts lower to. -/
macro "shape_node" : tactic => `(tactic| (
  split
  · try simp only [pure, Except.pure, bind, Except.bind]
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

/-- A `cond`'s last two clauses, the last on `true`, lower to the `if`
of the first's condition and the two bodies. -/
theorem lower_last_clauses {c t e m1 m2 last c1 t1 e1 : Term}
    (hkl : «key/1» last = .ok (.atom "true"))
    (hc : «lower/1» c = .ok (.tuple ⟨[.atom "ok", c1]⟩))
    (ht : «lower/1» t = .ok (.tuple ⟨[.atom "ok", t1]⟩))
    (he : «lower/1» e = .ok (.tuple ⟨[.atom "ok", e1]⟩)) :
    «lower/1» ((Term.tuple #[.atom "->", m1, (c.cons .nil).cons (t.cons .nil)]).cons
        ((Term.tuple #[.atom "->", m2, (last.cons .nil).cons (e.cons .nil)]).cons .nil)) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if", c1, t1, e1]]) := by
  rw [«lower/1».eq_def]
  simp_all [Term.list, scope_ok, bind, Except.bind, pure, Except.pure]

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
  split
  · have hl2 := lower_last_clauses (m1 := m1) (m2 := m2) hkl hc ht he
    try simp only [pure, Except.pure, bind, Except.bind]
    rw [«lower/1».eq_def]
    simp_all [Term.list, Erlang.erlang.«is_atom/1», Erlang.erlang.«=:=/2»]
  · rfl

/-- A `case` node, its two clauses as given. -/
abbrev caseNode (md s kd m1 p1 b1 m2 p2 b2 : Term) : Term :=
  .tuple #[.atom "case", md, Term.list [s, Term.list [.tuple #[kd, Term.list
    [.tuple #[.atom "->", m1, Term.list [Term.list [p1], b1]],
     .tuple #[.atom "->", m2, Term.list [Term.list [p2], b2]]]]]]]

/-- A `case` with its `true` clause first, on a subject that lowers to a
boolean, lowers to the `if`. -/
theorem lower_case_tf {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.atom "true"))
    (hp2 : «key/1» p2 = .ok (.atom "false"))
    (hb : Elixir.Burnish.Core.«boolean?/1» s1 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if", s1, l1, l2]]) := by
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  simp_all [Erlang.erlang.«is_atom/1»]

/-- And with its `false` clause first. -/
theorem lower_case_ft {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.atom "false"))
    (hp2 : «key/1» p2 = .ok (.atom "true"))
    (hb : Elixir.Burnish.Core.«boolean?/1» s1 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if", s1, l2, l1]]) := by
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  simp_all [Erlang.erlang.«is_atom/1»]

theorem wildcard_shape {p : Term} (h : «wildcard?/1» p = .ok (.atom "true")) :
    ∃ n md c, p = .tuple ⟨[.atom n, md, .atom c]⟩ := by
  unfold «wildcard?/1» at h
  dsimp only at h
  split at h
  · next n md c =>
    obtain ⟨v, hv⟩ := atoms_returns n c
    rw [hv, Lynx.Except.guard_ok] at h
    split at h
    · obtain ⟨⟨s, rfl⟩, ⟨c', rfl⟩⟩ := atoms_both hv
      exact ⟨s, md, c', rfl⟩
    · simp at h
  · simp at h

/-- A `case` with a clause for an atom and then a wildcard lowers to
the `if` on `==` with the atom. -/
theorem lower_case_atom {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term} {n : String}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.atom n))
    (hw : «wildcard?/1» p2 = .ok (.atom "true"))
    (hnb : Elixir.Burnish.Core.«boolean?/1» s1 = .ok (.atom "true") → n ≠ "true" ∧ n ≠ "false") :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if",
        .tuple #[.atom "op", .atom "eq", s1, .tuple #[.atom "lit", .atom n]], l1, l2]]) := by
  obtain ⟨wn, wm, wc, rfl⟩ := wildcard_shape hw
  have hk2 : «key/1» (.tuple ⟨[.atom wn, wm, .atom wc]⟩) =
      .ok (.tuple ⟨[.atom wn, wm, .atom wc]⟩) := by
    simp [«key/1»]
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  rcases boolean_bool s1 with hb | hb
  · obtain ⟨hn1, hn2⟩ := hnb hb
    simp_all [Erlang.erlang.«is_atom/1»]
  · simp_all [Erlang.erlang.«is_atom/1»]

/-- A `case` with a clause for a string and then a wildcard lowers to the
`if` on `==`, whatever its subject. -/
theorem lower_case_binary {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term} {b : ByteArray}
    {vd : Term.Bitstring.Valid b 0}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.bitstring b 0 vd))
    (hw : «wildcard?/1» p2 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if",
        .tuple #[.atom "op", .atom "eq", s1, .tuple #[.atom "lit", .bitstring b 0 vd]], l1, l2]]) := by
  obtain ⟨wn, wm, wc, rfl⟩ := wildcard_shape hw
  have hk2 : «key/1» (.tuple ⟨[.atom wn, wm, .atom wc]⟩) =
      .ok (.tuple ⟨[.atom wn, wm, .atom wc]⟩) := by
    simp [«key/1»]
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  rcases boolean_bool s1 with hb | hb <;>
    simp_all [Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»]

theorem lower_case_nil {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok .nil)
    (hw : «wildcard?/1» p2 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if",
        .tuple #[.atom "op", .atom "eq", s1, .tuple #[.atom "lit", .nil]], l1, l2]]) := by
  obtain ⟨wn, wm, wc, rfl⟩ := wildcard_shape hw
  have hk2 : «key/1» (.tuple ⟨[.atom wn, wm, .atom wc]⟩) =
      .ok (.tuple ⟨[.atom wn, wm, .atom wc]⟩) := by
    simp [«key/1»]
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  rcases boolean_bool s1 with hb | hb <;>
    simp_all [Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1», Erlang.erlang.«=:=/2»]

/-- A `case` with a `true` clause and then a wildcard, on a subject that
lowers to a boolean, lowers to the `if`. -/
theorem lower_case_tw {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.atom "true"))
    (hw : «wildcard?/1» p2 = .ok (.atom "true"))
    (hb : Elixir.Burnish.Core.«boolean?/1» s1 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if", s1, l1, l2]]) := by
  obtain ⟨wn, wm, wc, rfl⟩ := wildcard_shape hw
  have hk2 : «key/1» (.tuple ⟨[.atom wn, wm, .atom wc]⟩) =
      .ok (.tuple ⟨[.atom wn, wm, .atom wc]⟩) := by
    simp [«key/1»]
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  simp_all [Erlang.erlang.«is_atom/1»]

/-- And with a `false` clause first. -/
theorem lower_case_fw {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do")) (hp1 : «key/1» p1 = .ok (.atom "false"))
    (hw : «wildcard?/1» p2 = .ok (.atom "true"))
    (hb : Elixir.Burnish.Core.«boolean?/1» s1 = .ok (.atom "true")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "if", s1, l2, l1]]) := by
  obtain ⟨wn, wm, wc, rfl⟩ := wildcard_shape hw
  have hk2 : «key/1» (.tuple ⟨[.atom wn, wm, .atom wc]⟩) =
      .ok (.tuple ⟨[.atom wn, wm, .atom wc]⟩) := by
    simp [«key/1»]
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  simp_all [Erlang.erlang.«is_atom/1»]

theorem case_atom_shape (s t e md m1 m2 kd pa a w : Term)
    (requires : «case_atom_shape:requires/10» s t e md m1 m2 kd pa a w = .ok Term.true) :
    «case_atom_shape:ensures/10» s t e md m1 m2 kd pa a w = .ok Term.true := by
  obtain ⟨h123, hw⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  obtain ⟨h12, hpa⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h123
  obtain ⟨hd, ha⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h12
  have hab : a = .nil ∨ (∃ b vd, a = .bitstring b 0 vd) ∨ ∃ n, a = .atom n := by
    cases a <;> simp [Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»,
      Erlang.erlang.«=:=/2»] at ha ⊢
    all_goals (split at ha <;> simp_all)
  have hkd := key_of hd
  obtain ⟨ls, hs⟩ := lower_returns s
  obtain ⟨lt, hlt⟩ := lower_returns t
  obtain ⟨le, hle⟩ := lower_returns e
  rcases hab with rfl | ⟨b, vd, rfl⟩ | ⟨n, rfl⟩
  · have hkp := key_of_nil hpa
    simp only [«case_atom_shape:ensures/10», «case_atom_lowers?/10», hs, hlt, hle, bind, Except.bind,
      pure, Except.pure]
    split
    · rename_i s1 t1 e1
      have h := lower_case_nil (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkp hw
      simp only [caseNode] at h
      rcases boolean_bool s1 with hb | hb <;>
        simp_all [Erlang.erlang.«=:=/2», Term.true, Erlang.erlang.«is_boolean/1»]
    · rfl
  · have hkp := key_of_binary hpa
    simp only [«case_atom_shape:ensures/10», «case_atom_lowers?/10», hs, hlt, hle, bind, Except.bind,
      pure, Except.pure]
    split
    · rename_i s1 t1 e1
      have h := lower_case_binary (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkp hw
      simp only [caseNode] at h
      rcases boolean_bool s1 with hb | hb <;>
        simp_all [Erlang.erlang.«=:=/2», Term.true, Erlang.erlang.«is_boolean/1»]
    · rfl
  have hkp := key_of hpa
  simp only [«case_atom_shape:ensures/10», «case_atom_lowers?/10», hs, hlt, hle, bind, Except.bind,
    pure, Except.pure]
  split
  · rename_i s1 t1 e1
    rcases boolean_bool s1 with hb | hb
    · by_cases hn : n = "true" ∨ n = "false"
      · rcases hn with rfl | rfl <;>
          simp_all [Erlang.erlang.«is_boolean/1», Lynx.Except.orElse, Lynx.Except.andAlso, Term.true]
      · have h := lower_case_atom (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkp hw
          (fun _ => ⟨fun e => hn (.inl e), fun e => hn (.inr e)⟩)
        simp only [caseNode] at h
        simp_all [Erlang.erlang.«=:=/2», Term.true, Erlang.erlang.«is_boolean/1»]
    · have h := lower_case_atom (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkp hw
        (fun e => by simp_all)
      simp only [caseNode] at h
      simp_all [Erlang.erlang.«=:=/2», Term.true]
  · rfl

theorem case_wild_shape (s t e md m1 m2 kd pt pf w : Term)
    (requires : «case_wild_shape:requires/10» s t e md m1 m2 kd pt pf w = .ok Term.true) :
    «case_wild_shape:ensures/10» s t e md m1 m2 kd pt pf w = .ok Term.true := by
  obtain ⟨h123, hw⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  obtain ⟨h12, hf⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h123
  obtain ⟨hd, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h12
  have hkd := key_of hd
  have hkt := key_of ht
  have hkf := key_of hf
  obtain ⟨ls, hs⟩ := lower_returns s
  obtain ⟨lt, hlt⟩ := lower_returns t
  obtain ⟨le, hle⟩ := lower_returns e
  simp only [«case_wild_shape:ensures/10», «case_wild_lowers?/10», hs, hlt, hle, bind, Except.bind,
    pure, Except.pure]
  split
  · rename_i s1 t1 e1
    rcases boolean_bool s1 with hb | hb
    · have tw := lower_case_tw (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkt hw hb
      have fw := lower_case_fw (md := md) (m1 := m1) (m2 := m2) hs hle hlt hkd hkf hw hb
      simp only [caseNode] at tw fw
      simp_all [Erlang.erlang.«=:=/2», Term.true]
    · simp [hb, Term.true]
  · rfl

theorem case_shape (s t e md m1 m2 kd pt pf : Term)
    (requires : «case_shape:requires/9» s t e md m1 m2 kd pt pf = .ok Term.true) :
    «case_shape:ensures/9» s t e md m1 m2 kd pt pf = .ok Term.true := by
  obtain ⟨h12, hf⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp requires
  obtain ⟨hd, ht⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp h12
  have hkd := key_of hd
  have hkt := key_of ht
  have hkf := key_of hf
  obtain ⟨ls, hs⟩ := lower_returns s
  obtain ⟨lt, hlt⟩ := lower_returns t
  obtain ⟨le, hle⟩ := lower_returns e
  simp only [«case_shape:ensures/9», «case_lowers?/9», hs, hlt, hle, bind, Except.bind, pure,
    Except.pure]
  split
  · rename_i s1 t1 e1
    rcases boolean_bool s1 with hb | hb
    · have tf := lower_case_tf (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hkt hkf hb
      have ft := lower_case_ft (md := md) (m1 := m1) (m2 := m2) hs hle hlt hkd hkf hkt hb
      simp only [caseNode] at tf ft
      simp_all [Erlang.erlang.«=:=/2», Term.true]
    · simp [hb, Term.true]
  · rfl

/-- `and`, `or` and `not` on a left operand that lowers to a boolean. -/
theorem lower_and {a b md a1 b1 : Term}
    (ha : «lower/1» a = .ok (.tuple ⟨[.atom "ok", a1]⟩))
    (hb : «lower/1» b = .ok (.tuple ⟨[.atom "ok", b1]⟩))
    (hbool : Elixir.Burnish.Core.«boolean?/1» a1 = .ok (.atom "true")) :
    «lower/1» (.tuple #[.atom "and", md, Term.list [a, b]]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "and", a1, b1]]) := by
  rw [«lower/1».eq_def]
  simp_all [Term.list, Erlang.erlang.«is_atom/1»]

theorem lower_or {a b md a1 b1 : Term}
    (ha : «lower/1» a = .ok (.tuple ⟨[.atom "ok", a1]⟩))
    (hb : «lower/1» b = .ok (.tuple ⟨[.atom "ok", b1]⟩))
    (hbool : Elixir.Burnish.Core.«boolean?/1» a1 = .ok (.atom "true")) :
    «lower/1» (.tuple #[.atom "or", md, Term.list [a, b]]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "or", a1, b1]]) := by
  rw [«lower/1».eq_def]
  simp_all [Term.list, Erlang.erlang.«is_atom/1»]

theorem lower_not {a md a1 : Term}
    (ha : «lower/1» a = .ok (.tuple ⟨[.atom "ok", a1]⟩))
    (hbool : Elixir.Burnish.Core.«boolean?/1» a1 = .ok (.atom "true")) :
    «lower/1» (.tuple #[.atom "not", md, Term.list [a]]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "not", a1]]) := by
  rw [«lower/1».eq_def]
  simp_all [Term.list, Erlang.erlang.«is_atom/1»]

theorem strict_shape (a b md : Term) : «strict_shape:ensures/3» a b md = .ok Term.true := by
  obtain ⟨la, ha⟩ := lower_returns a
  obtain ⟨lb, hb⟩ := lower_returns b
  simp only [«strict_shape:ensures/3», «strict_lowers?/3», ha, hb, bind, Except.bind, pure,
    Except.pure]
  split
  · rename_i a1 b1
    rcases boolean_bool a1 with hbool | hbool
    · have e1 := lower_and (md := md) ha hb hbool
      have e2 := lower_or (md := md) ha hb hbool
      have e3 := lower_not (md := md) ha hbool
      simp_all [Erlang.erlang.«=:=/2», Term.true]
    · simp [hbool, Term.true]
  · rfl

theorem nil_check_shape (a md : Term) : «nil_check_shape:ensures/2» a md = .ok Term.true := by
  obtain ⟨la, ha⟩ := lower_returns a
  simp only [«nil_check_shape:ensures/2», «nil_check_lowers?/2», ha, bind, Except.bind]
  split
  · rw [«lower/1».eq_def]
    simp_all [Term.list, Erlang.erlang.«=:=/2»]
  · rfl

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
  by_cases hb : Erlang.erlang.«is_binary/1» v = .ok Term.true
  · obtain ⟨b, vd, rfl⟩ := binary_of hb
    simp [lower_binary, Erlang.erlang.«=:=/2»]
  simp only [Term.true] at hb
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», hb,
      Erlang.erlang.«=:=/2»] at requires <;>
    simp [lower_integer, lower_atom, lower_nil, Erlang.erlang.«=:=/2»]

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

theorem matches_bitstring (b : ByteArray) (bits : Fin 8) (vd : Term.Bitstring.Valid b bits) :
    «matches?/1» (.bitstring b bits vd) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all [Term.false])

theorem matches_nil : «matches?/1» .nil = .ok Term.false := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all [Term.false])

/-- An atom, a bitstring or `[]`, a `case` clause's pattern, holds no
match. -/
theorem matches_of_atomOrBinary {v : Term} (h : atomOrBinary v = .atom "true") :
    «matches?/1» v = .ok Term.false := by
  unfold atomOrBinary at h
  split at h
  · exact matches_atom _
  · exact matches_bitstring _ _ _
  · exact matches_nil
  · simp at h

/-- A list holds a match where its head or its tail does, unless it is
the clause list `lower/1` reads a `with` from. -/
theorem matches_cons_nil (a : Term) :
    «matches?/1» (.cons a .nil) = Lynx.Except.orElse («matches?/1» a) («matches?/1» .nil) true := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

theorem matches_cons_of {a b : Term}
    (hb : ∀ k body, b ≠ .cons (.cons (.tuple ⟨[k, body]⟩) .nil) .nil) :
    «matches?/1» (.cons a b) = Lynx.Except.orElse («matches?/1» a) («matches?/1» b) true := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

/-- The clause list a `with` is read from holds a match only where its
first clause does: its body is a scope of its own. -/
theorem matches_with_clauses (md args k body : Term) :
    «matches?/1» (.cons (.tuple ⟨[.atom "<-", md, args]⟩) (.cons (.cons (.tuple ⟨[k, body]⟩) .nil) .nil)) =
      «matches?/1» (.tuple ⟨[.atom "<-", md, args]⟩) := by
  rw [«matches?/1».eq_def]
  rfl

/-- A `with` binds nothing after it. -/
theorem matches_with (md args : Term) :
    «matches?/1» (.tuple ⟨[.atom "with", md, args]⟩) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  rfl

theorem matches_pair (a b : Term) :
    «matches?/1» (.tuple ⟨[a, b]⟩) = Lynx.Except.orElse («matches?/1» a) («matches?/1» b) true := by
  rw [«matches?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

/-- A node whose form is neither a match's nor one that runs a part in a
scope of its own is a match only where its arguments hold one. -/
theorem matches_node {s : String}
    (hs : s ≠ "=" ∧ s ≠ "with" ∧ s ≠ "if" ∧ s ≠ "unless" ∧ s ≠ "->" ∧ s ≠ "&&" ∧ s ≠ "||" ∧
      s ≠ "and" ∧ s ≠ "or")
    (md args : Term) :
    «matches?/1» (.tuple ⟨[.atom s, md, args]⟩) = «matches?/1» args := by
  obtain ⟨hs1, hs0, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hs
  rw [«matches?/1».eq_def]
  split <;> rename_i heq <;>
    (try simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, reduceCtorEq]
      at heq) <;>
    (try obtain ⟨h1, h2, h3⟩ := heq) <;> (try subst_vars) <;>
    simp_all [matches_atom, Term.false]

/-- An `if` holds a match only where its condition does: its clauses
are scopes of their own. -/
theorem matches_if (md c cl : Term) :
    «matches?/1» (.tuple ⟨[.atom "if", md, .cons c (.cons cl .nil)]⟩) = «matches?/1» c := by
  rw [«matches?/1».eq_def]
  rfl

theorem matches_unless (md c cl : Term) :
    «matches?/1» (.tuple ⟨[.atom "unless", md, .cons c (.cons cl .nil)]⟩) = «matches?/1» c := by
  rw [«matches?/1».eq_def]
  rfl

/-- A clause holds a match only where its head does: its body is a scope
of its own. -/
theorem matches_clause (md h b : Term) :
    «matches?/1» (.tuple ⟨[.atom "->", md, .cons h (.cons b .nil)]⟩) = «matches?/1» h := by
  rw [«matches?/1».eq_def]
  rfl

/-- `&&` and `||` hold a match only where their left operand does: the
right runs in a scope of its own. -/
theorem matches_and (md a b : Term) :
    «matches?/1» (.tuple ⟨[.atom "&&", md, .cons a (.cons b .nil)]⟩) = «matches?/1» a := by
  rw [«matches?/1».eq_def]
  rfl

theorem matches_or (md a b : Term) :
    «matches?/1» (.tuple ⟨[.atom "||", md, .cons a (.cons b .nil)]⟩) = «matches?/1» a := by
  rw [«matches?/1».eq_def]
  rfl

theorem matches_strict_and (md a b : Term) :
    «matches?/1» (.tuple ⟨[.atom "and", md, .cons a (.cons b .nil)]⟩) = «matches?/1» a := by
  rw [«matches?/1».eq_def]
  rfl

theorem matches_strict_or (md a b : Term) :
    «matches?/1» (.tuple ⟨[.atom "or", md, .cons a (.cons b .nil)]⟩) = «matches?/1» a := by
  rw [«matches?/1».eq_def]
  rfl

-- A case per clause of `matches?/1`, more than Lean's default budget.
set_option maxHeartbeats 800000 in
/-- Whether code holds a match is a boolean on every term. -/
theorem matches_bool (x : Term) : IsBool («matches?/1» x) := by
  induction x using «matches?/1».induct with
  | case1 => simp [«matches?/1», IsBool]
  | case2 md args => rw [matches_with]; simp [IsBool, Term.false]
  | case3 md c cl ih => rw [matches_if]; exact ih
  | case4 md c cl ih => rw [matches_unless]; exact ih
  | case5 md h b ih => rw [matches_clause]; exact ih
  | case6 md a b ih => rw [matches_and]; exact ih
  | case7 md a b ih => rw [matches_or]; exact ih
  | case8 md a b ih => rw [matches_strict_and]; exact ih
  | case9 md a b ih => rw [matches_strict_or]; exact ih
  | case10 form md args _ _ _ _ _ _ _ _ _ ihf iha =>
    have e : «matches?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («matches?/1» form) («matches?/1» args) true := by
      rw [«matches?/1».eq_def]
      split <;> simp_all
    rw [e]
    exact orElse_bool ihf iha
  | case11 a b iha ihb =>
    rw [matches_pair]
    exact orElse_bool iha ihb
  | case12 md args k body ih =>
    rw [matches_with_clauses]
    exact ih
  | case13 a b hn iha ihb =>
    have e : «matches?/1» (.cons a b) =
        Lynx.Except.orElse («matches?/1» a) («matches?/1» b) true := by
      rw [«matches?/1».eq_def]
      split
      all_goals first
        | (simp_all; done)
        | (rename_i heq
           simp only [Term.cons.injEq] at heq
           obtain ⟨rfl, rfl⟩ := heq
           exact absurd rfl (hn _ _ _ _ rfl))
    rw [e]
    exact orElse_bool iha ihb
  | case14 =>
    rw [«matches?/1».eq_def]
    split <;> simp_all [IsBool, Term.false]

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

/-- A pair whose elements hold no match holds none. -/
theorem matches_pair_false {a b : Term} (ha : «matches?/1» a = .ok Term.false)
    (hb : «matches?/1» b = .ok Term.false) : «matches?/1» (.tuple ⟨[a, b]⟩) = .ok Term.false := by
  rw [matches_pair, ha, hb]
  simp [Term.false]

/-- A list that holds no match has a head that holds none. -/
theorem matches_head_false {a b : Term} (h : «matches?/1» (.cons a b) = .ok Term.false) :
    «matches?/1» a = .ok Term.false := by
  rw [«matches?/1».eq_def] at h
  split at h
  all_goals first
    | exact h
    | exact (orElse_false_both (matches_bool _) h).1
    | (simp_all; done)
    | (rename_i heq; simp at heq; obtain ⟨rfl, -⟩ := heq
       first | exact h | exact (orElse_false_both (matches_bool _) h).1)

/-- A list whose head and tail hold no match holds none. -/
theorem matches_cons_false {a b : Term} (ha : «matches?/1» a = .ok Term.false)
    (hb : «matches?/1» b = .ok Term.false) : «matches?/1» (.cons a b) = .ok Term.false := by
  rw [«matches?/1».eq_def]
  split
  all_goals first
    | (simp_all [Term.false]; done)
    | (rename_i heq; simp at heq; obtain ⟨rfl, -⟩ := heq; exact ha)

-- A case per clause of `binds?/1`, more than Lean's default budget.
set_option maxHeartbeats 800000 in
/-- Where `binds?/1` finds no match, `matches?/1` finds none: it looks
for fewer, only those with two operands. -/
theorem matches_of_binds (x : Term) (h : «binds?/1» x = .ok Term.false) :
    «matches?/1» x = .ok Term.false := by
  induction x using «binds?/1».induct with
  | case1 => simp [«binds?/1», Term.false] at h
  | case2 md args => exact matches_with md args
  | case3 md c cl ih => rw [binds_scope "if" (by decide)] at h; rw [matches_if]; exact ih h
  | case4 md c cl ih => rw [binds_scope "unless" (by decide)] at h; rw [matches_unless]; exact ih h
  | case5 md hd b ih => rw [binds_scope "->" (by decide)] at h; rw [matches_clause]; exact ih h
  | case6 md a b ih => rw [binds_scope "&&" (by decide)] at h; rw [matches_and]; exact ih h
  | case7 md a b ih => rw [binds_scope "||" (by decide)] at h; rw [matches_or]; exact ih h
  | case8 md a b ih => rw [binds_scope "and" (by decide)] at h; rw [matches_strict_and]; exact ih h
  | case9 md a b ih => rw [binds_scope "or" (by decide)] at h; rw [matches_strict_or]; exact ih h
  | case10 form md args nq nw _ _ _ _ _ _ _ ihf iha =>
    have e : «binds?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («binds?/1» form) («binds?/1» args) true := by
      rw [«binds?/1».eq_def]
      split <;> simp_all
    rw [e] at h
    obtain ⟨hf, ha⟩ := orElse_false_both (binds_bool form) h
    have hmf := ihf hf
    have hma := iha ha
    have head : ∀ {a b : Term}, args = .cons a (.cons b .nil) → «matches?/1» a = .ok Term.false := by
      rintro a b rfl
      exact matches_head_false hma
    rw [«matches?/1».eq_def]
    split
    · rename_i heq
      simp at heq
      exact absurd heq.1 nq
    · rename_i heq
      simp at heq
      exact absurd heq.1 nw
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      exact head heq.2.2
    · rename_i heq
      simp at heq
      obtain ⟨rfl, -, rfl⟩ := heq
      rw [hmf, hma]
      simp [Term.false]
    · rename_i heq
      simp at heq
    · rename_i heq
      simp at heq
    · rename_i heq
      simp at heq
    · rename_i _ _ _ _ _ _ _ _ _ hg _ _ _
      exact absurd rfl (hg form md args)
  | case11 a b iha ihb =>
    rw [binds_pair] at h
    obtain ⟨h1, h2⟩ := orElse_false_both (binds_bool a) h
    rw [matches_pair, iha h1, ihb h2]
    simp [Term.false]
  | case12 a b iha ihb =>
    rw [binds_cons] at h
    obtain ⟨h1, h2⟩ := orElse_false_both (binds_bool a) h
    exact matches_cons_false (iha h1) (ihb h2)
  | case13 x =>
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
  cases x <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»,
      Erlang.erlang.«=:=/2»] at h <;>
    first
      | exact opaque_ok h
      | exact matches_atom _
      | exact matches_integer _
      | exact matches_bitstring _ _ _
      | exact matches_nil

/-- A pattern `pattern/1` reads holds no match: it refuses one. -/
theorem pattern_matches (p : Term) :
    ∀ q, «pattern/1» p = .ok (.tuple ⟨[.atom "ok", q]⟩) → «matches?/1» p = .ok Term.false := by
  induction p using «pattern/1».induct with
  | case1 md v ih =>
    intro q h
    rw [«pattern/1».eq_1] at h
    rw [matches_node (by decide), matches_cons_false (ih q h) matches_nil]
  | case2 md els ih =>
    intro q h
    rw [«pattern/1».eq_2] at h
    simp only [bind, Except.bind] at h
    rw [matches_node (by decide)]
    repeat' split at h
    all_goals first | (simp at h; done) | exact ih _ (by assumption)
  | case3 name md ctx n1 n2 =>
    intro q h
    rw [«pattern/1».eq_3 _ _ _ n1 n2] at h
    cases name <;> simp [Erlang.erlang.«is_atom/1»] at h
    split at h
    · rename_i heq
      simp at heq
      obtain ⟨-, rfl⟩ := heq
      exact matches_variable _ _ _
    · simp at h
  | case4 a b iha ihb =>
    intro q h
    rw [«pattern/1».eq_4] at h
    simp only [bind, Except.bind] at h
    rw [matches_pair]
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (rw [iha _ (by assumption), ihb _ (by assumption)]; simp [Term.false])
  | case5 md hd tl ihh iht =>
    intro q h
    rw [«pattern/1».eq_5] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (refine matches_cons_false ?_ matches_nil
         rw [matches_node (by decide)]
         exact matches_cons_false (ihh _ (by assumption))
           (matches_cons_false (iht _ (by assumption)) matches_nil))
  | case6 hd tl n ihh iht =>
    intro q h
    rw [«pattern/1».eq_6 _ _ n] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | exact matches_cons_false (ihh _ (by assumption)) (iht _ (by assumption))
  | case7 v n1 n2 n3 n4 n5 n6 =>
    intro q h
    rw [«pattern/1».eq_7 _ n1 n2 n3 n4 n5 n6] at h
    unfold «literal_pattern/1» at h
    cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1»,
      Erlang.erlang.«is_binary/1», Erlang.erlang.«=:=/2»] at h
    all_goals first
      | exact matches_atom _
      | exact matches_integer _
      | exact matches_bitstring _ _ _
      | exact matches_nil
      | (split at h <;> simp_all [matches_nil])

/-- What `clause/3` built: its pattern holds no match, and what it was
given to try next is a term. -/
theorem clause_matches {p b r t : Term} (h : «clause/3» p b r = .ok (.tuple ⟨[.atom "ok", t]⟩)) :
    «matches?/1» p = .ok Term.false ∧ ∃ t', r = .tuple ⟨[.atom "ok", t']⟩ := by
  unfold «clause/3» at h
  split at h
  · simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | exact ⟨pattern_matches _ _ (by assumption), _, rfl⟩
  · simp at h

theorem binding_matches {k p s t r : Term}
    (h : «binding/4» k p s t = .ok (.tuple ⟨[.atom "ok", r]⟩)) : «matches?/1» p = .ok Term.false := by
  unfold «binding/4» at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · split at h
      · exact (clause_matches (by assumption)).1
      · simp at h
  · simp at h

theorem matched_matches {code s p1 b1 p2 b2 t : Term}
    (h : «matched/6» code s p1 b1 p2 b2 = .ok (.tuple ⟨[.atom "ok", t]⟩)) :
    («matches?/1» p1 = .ok Term.false ∧ «matches?/1» p2 = .ok Term.false) ∨
      «matches?/1» code = .ok Term.false := by
  unfold «matched/6» at h
  obtain ⟨r2, hr2⟩ := clause_returns p2 b2 (.tuple #[.atom "ok", .tuple #[.atom "fail"]])
  obtain ⟨r1, hr1⟩ := clause_returns p1 b1 r2
  rw [hr2] at h
  simp only [bind, Except.bind, hr1] at h
  split at h
  · left
    rename_i chain
    obtain ⟨m1, t2, rfl⟩ := clause_matches hr1
    exact ⟨m1, (clause_matches hr2).1⟩
  · exact .inr (opaque_ok h)

/-- A key `lower/1` reads holds no match. -/
theorem key_ok {k : Term} {n : String} (h : «key/1» k = .ok (.atom n)) :
    «matches?/1» k = .ok Term.false := by
  unfold «key/1» at h
  split at h
  · simp at h
    subst h
    rw [matches_node (by decide), matches_cons_nil, matches_atom, matches_nil]
    simp [Term.false]
  · simp at h
    subst h
    exact matches_atom _

/-- A key whose value is an atom or a bitstring holds no match. -/
theorem key_ok_atomOrBinary {k v : Term} (h : «key/1» k = .ok v)
    (ha : atomOrBinary v = .atom "true") : «matches?/1» k = .ok Term.false := by
  unfold «key/1» at h
  split at h
  · simp at h
    subst h
    rw [matches_node (by decide), matches_cons_nil, matches_of_atomOrBinary ha, matches_nil]
    simp [Term.false]
  · simp at h
    subst h
    exact matches_of_atomOrBinary ha

/-- A pattern `wildcard?/1` takes is a variable, which holds no match. -/
theorem wildcard_matches {p : Term} (h : «wildcard?/1» p = .ok (.atom "true")) :
    «matches?/1» p = .ok Term.false := by
  unfold «wildcard?/1» at h
  dsimp only at h
  split at h
  · next n md c =>
    obtain ⟨v, hv⟩ := atoms_returns n c
    rw [hv, Lynx.Except.guard_ok] at h
    split at h
    · obtain ⟨⟨s, rfl⟩, ⟨c', rfl⟩⟩ := atoms_both hv
      exact matches_variable s c' md
    · simp at h
  · simp at h

theorem key_do {k : Term} (h : «key/1» k = .ok (.atom "do")) : «matches?/1» k = .ok Term.false :=
  key_ok h

theorem key_else {k : Term} (h : «key/1» k = .ok (.atom "else")) :
    «matches?/1» k = .ok Term.false :=
  key_ok h

theorem key_true {k : Term} (h : «key/1» k = .ok (.atom "true")) :
    «matches?/1» k = .ok Term.false :=
  key_ok h

theorem key_false {k : Term} (h : «key/1» k = .ok (.atom "false")) :
    «matches?/1» k = .ok Term.false :=
  key_ok h

/-- Closes a goal that some code holds no match, splitting the lists the
simp set cannot: whether a list is the clause list of a `with` depends
on its head. -/
macro "matches_simp" : tactic => `(tactic| (
  try simp_all [matches_node, matches_if, matches_unless, matches_clause, matches_and, matches_or,
    matches_strict_and, matches_strict_or, matches_with, matches_with_clauses,
    matches_nil, matches_atom, key_do, key_else,
    key_true, key_false, key_ok, key_ok_atomOrBinary, wildcard_matches, matches_of_atomOrBinary,
    Term.false]
  all_goals repeat' (first
    | (simp_all [matches_nil, matches_atom, key_do, key_else, key_true, key_false, key_ok,
        key_ok_atomOrBinary, wildcard_matches, matches_of_atomOrBinary, Term.false]; done)
    | exact key_ok (by assumption)
    | exact wildcard_matches (by assumption)
    | exact key_ok_atomOrBinary (by assumption) (by assumption)
    | apply matches_cons_false
    | apply matches_pair_false
    | rw [matches_clause]
    | rw [matches_node (by decide)])))

/-- A clause of `lower/1` that returned: each part it lowered returned
too, and by `ih` holds no match; a part read as a key holds none either. -/
macro "no_match_clause" h:ident : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  try simp only [atom_or_binary_eq, Lynx.Except.guard_ok] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact opaque_ok $h
    | exact literal_ok $h
    | (simp at $h:ident; done)
    | (refine (fun hm => ?_) (binding_matches $h)
       matches_simp
       done)
    | (refine (fun (hm : _ ∨ _) => ?_) (matched_matches $h)
       rcases hm with ⟨_, _⟩ | _ <;> matches_simp <;> done)
    | matches_simp))

theorem lower_block' (md v : Term) :
    «lower/1» (.tuple ⟨[.atom "__block__", md, .cons v .nil]⟩) = «lower/1» v := by
  rw [«lower/1».eq_def]
  all_goals first | rfl | simp

-- A case per clause of `lower/1`, more than Lean's default budget.
set_option maxHeartbeats 4000000 in
theorem lower_binds_nothing (x : Term) :
    (∃ t, «lower/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) → «matches?/1» x = .ok Term.false := by
  induction x using «lower/1».induct with
  | case1 m v ih =>
    rintro ⟨t, h⟩
    rw [lower_block'] at h
    rw [matches_node (by decide), matches_cons_nil, ih ⟨t, h⟩, matches_nil]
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

/-! A `case` and a `with` lower to the match chains their meaning laws
start from (`case_chain_lowers`, `with_chain_lowers`). -/

/-- Whether a core pattern binds each name once is a boolean. -/
theorem core_distinct_bool (l : Term) : IsBool (Elixir.Burnish.Core.«distinct?/1» l) := by
  induction l using Elixir.Burnish.Core.«distinct?/1».induct with
  | case1 o rest ih =>
    rw [Elixir.Burnish.Core.«distinct?/1».eq_def]
    rcases Lowering.member_bool' o rest with h | h <;> simp [h, IsBool]
    exact ih
  | case2 l n1 =>
    rw [Elixir.Burnish.Core.«distinct?/1».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · simp [IsBool, pure, Except.pure]

/-- An `or` of booleans that gives `false` had both sides give it. -/
theorem orElse_false {a b : Except Exception Term} {bb : Bool} (ha : IsBool a)
    (h : Lynx.Except.orElse a b bb = .ok (.atom "false")) :
    a = .ok (.atom "false") ∧ b = .ok (.atom "false") := by
  rcases ha with rfl | rfl <;> simp_all

theorem is_atom_bool (x : Term) : IsBool (Erlang.erlang.«is_atom/1» x) := by
  unfold Erlang.erlang.«is_atom/1»; split <;> simp [IsBool, Term.true, Term.false]

theorem is_binary_bool (x : Term) : IsBool (Erlang.erlang.«is_binary/1» x) := by
  unfold Erlang.erlang.«is_binary/1»; split <;> simp [IsBool, Term.true, Term.false]

/-- A first pattern `atomic?/1` refuses has a key that is no atom, no
binary and not `[]`, which is what `lower/1`'s guard tests. -/
theorem atomic_false {p : Term} (h : «atomic?/1» p = .ok (.atom "false")) :
    ∃ k, «key/1» p = .ok k ∧ Erlang.erlang.«is_atom/1» k = .ok (.atom "false") ∧
      Erlang.erlang.«is_binary/1» k = .ok (.atom "false") ∧
      Erlang.erlang.«=:=/2» k .nil = .ok (.atom "false") := by
  unfold «atomic?/1» at h
  split at h
  · next md v =>
    obtain ⟨h12, h3⟩ := orElse_false (orElse_bool (is_atom_bool _) (is_binary_bool _)) h
    obtain ⟨h1, h2⟩ := orElse_false (is_atom_bool _) h12
    exact ⟨v, by unfold «key/1»; simp, h1, h2, h3⟩
  · next hne =>
    obtain ⟨h12, h3⟩ := orElse_false (orElse_bool (is_atom_bool _) (is_binary_bool _)) h
    obtain ⟨h1, h2⟩ := orElse_false (is_atom_bool _) h12
    refine ⟨p, ?_, h1, h2, h3⟩
    unfold «key/1»
    split
    · next md k => exact (hne md k rfl).elim
    · simp

theorem atomic_bool (p : Term) : IsBool («atomic?/1» p) := by
  unfold «atomic?/1»
  split <;> exact orElse_bool (orElse_bool (is_atom_bool _) (is_binary_bool _)) (exact_bool _ _)

/-- A `case` of two clauses whose first pattern is no atom, binary or
`[]`, and whose patterns each bind a name once, lowers to the match
chain. -/
theorem lower_case_chain {s b1 b2 md kd m1 m2 p1 p2 s1 l1 l2 q1 q2 n1 n2 k : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (h1 : «lower/1» b1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (h2 : «lower/1» b2 = .ok (.tuple ⟨[.atom "ok", l2]⟩))
    (hkd : «key/1» kd = .ok (.atom "do"))
    (hq1 : «pattern/1» p1 = .ok (.tuple ⟨[.atom "ok", q1]⟩))
    (hq2 : «pattern/1» p2 = .ok (.tuple ⟨[.atom "ok", q2]⟩))
    (hn1 : Elixir.Burnish.Core.«names/2» q1 .nil = .ok n1)
    (hd1 : Elixir.Burnish.Core.«distinct?/1» n1 = .ok (.atom "true"))
    (hn2 : Elixir.Burnish.Core.«names/2» q2 .nil = .ok n2)
    (hd2 : Elixir.Burnish.Core.«distinct?/1» n2 = .ok (.atom "true"))
    (hk : «key/1» p1 = .ok k) (hia : Erlang.erlang.«is_atom/1» k = .ok (.atom "false"))
    (hib : Erlang.erlang.«is_binary/1» k = .ok (.atom "false"))
    (hie : Erlang.erlang.«=:=/2» k .nil = .ok (.atom "false")) :
    «lower/1» (caseNode md s kd m1 p1 b1 m2 p2 b2) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "case", s1, .tuple #[.atom "match", q1, l1,
        .tuple #[.atom "match", q2, l2, .tuple #[.atom "fail"]]]]]) := by
  obtain ⟨k2, hk2⟩ := key_returns p2
  have ha : ∀ n, k ≠ .atom n := by
    rintro n rfl; simp [Erlang.erlang.«is_atom/1», Term.true] at hia
  rw [«lower/1».eq_def]
  simp only [caseNode, Term.list]
  rcases boolean_bool s1 with hb' | hb' <;>
    simp_all [«matched/6», «clause/3», Lynx.Except.orElse]

/-- What `distinct?/1` in the law asks, through `Core.names/2`. -/
theorem distinct_cases (q : Term) :
    «distinct?/1» q = .ok (.atom "false") ∨
      ∃ n, Elixir.Burnish.Core.«names/2» q .nil = .ok n ∧
        Elixir.Burnish.Core.«distinct?/1» n = .ok (.atom "true") ∧
        «distinct?/1» q = .ok (.atom "true") := by
  obtain ⟨n, hn⟩ := Lowering.names_returns q .nil
  rcases core_distinct_bool n with hd | hd
  · exact .inr ⟨n, hn, hd, by simp [«distinct?/1», hn, hd]⟩
  · exact .inl (by simp [«distinct?/1», hn, hd])

theorem case_chain_shape (s p1 t p2 e md m1 m2 kd : Term)
    (requires : «case_chain_shape:requires/9» s p1 t p2 e md m1 m2 kd = .ok Term.true) :
    «case_chain_shape:ensures/9» s p1 t p2 e md m1 m2 kd = .ok Term.true := by
  have hkd := key_of requires
  obtain ⟨ls, hs⟩ := lower_returns s
  obtain ⟨lt, hlt⟩ := lower_returns t
  obtain ⟨le, hle⟩ := lower_returns e
  obtain ⟨r1, hr1⟩ := pattern_returns p1
  obtain ⟨r2, hr2⟩ := pattern_returns p2
  simp only [«case_chain_shape:ensures/9», «case_chain_lowers?/9», hs, hlt, hle, hr1, hr2, bind,
    Except.bind, pure, Except.pure]
  split
  · rename_i s1 t1 e1 q1 q2
    rcases atomic_bool p1 with ha | ha
    · simp [ha, Term.true]
    · rcases distinct_cases q1 with d1 | ⟨n1, hn1, hd1, d1⟩
      · simp [ha, d1, Erlang.erlang.«not/1», Term.true]
      · rcases distinct_cases q2 with d2 | ⟨n2, hn2, hd2, d2⟩
        · simp [ha, d1, d2, Erlang.erlang.«not/1», Term.true]
        · obtain ⟨k, hk, hia, hib, hie⟩ := atomic_false ha
          have low := lower_case_chain (md := md) (m1 := m1) (m2 := m2) hs hlt hle hkd hr1 hr2
            hn1 hd1 hn2 hd2 hk hia hib hie
          simp only [caseNode, Term.list] at low
          simp [ha, d1, d2, low, Erlang.erlang.«not/1», Erlang.erlang.«=:=/2», Term.true]
  · rfl

/-- The clause list of `with p <- s do b end`. -/
theorem lower_with_clause {s b m kd p s1 b1 q n : Term}
    (hs : «lower/1» s = .ok (.tuple ⟨[.atom "ok", s1]⟩))
    (hb : «lower/1» b = .ok (.tuple ⟨[.atom "ok", b1]⟩))
    (hkd : «key/1» kd = .ok (.atom "do"))
    (hq : «pattern/1» p = .ok (.tuple ⟨[.atom "ok", q]⟩))
    (hn : Elixir.Burnish.Core.«names/2» q .nil = .ok n)
    (hd : Elixir.Burnish.Core.«distinct?/1» n = .ok (.atom "true")) :
    «lower/1» (Term.list [.tuple #[.atom "<-", m, Term.list [p, s]], Term.list [.tuple #[kd, b]]]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "case", s1, .tuple #[.atom "match", q, b1,
        .tuple #[.atom "subject"]]]]) := by
  rw [«lower/1».eq_def]
  simp only [Term.list]
  simp_all [«binding/4», «clause/3»]

theorem with_shape (s p b md m kd : Term)
    (requires : «with_shape:requires/6» s p b md m kd = .ok Term.true) :
    «with_shape:ensures/6» s p b md m kd = .ok Term.true := by
  have hkd := key_of requires
  obtain ⟨ls, hs⟩ := lower_returns s
  obtain ⟨lb, hb⟩ := lower_returns b
  obtain ⟨r, hr⟩ := pattern_returns p
  simp only [«with_shape:ensures/6», «with_lowers?/6», hs, hb, hr, bind, Except.bind, pure,
    Except.pure]
  split
  · rename_i s1 b1 q
    rcases distinct_cases q with d | ⟨n, hn, hd, d⟩
    · simp [d, Term.true]
    · have inner := lower_with_clause (m := m) hs hb hkd hr hn hd
      have outer : «lower/1» (.tuple #[.atom "with", md, Term.list [.tuple #[.atom "<-", m,
          Term.list [p, s]], Term.list [.tuple #[kd, b]]]]) =
          .ok (.tuple #[.atom "ok", .tuple #[.atom "case", s1, .tuple #[.atom "match", q, b1,
            .tuple #[.atom "subject"]]]]) := by
        rw [«lower/1».eq_def]
        simp only [Term.list] at inner ⊢
        simp [inner, «withed/2»]
      simp only [Term.list] at outer
      simp [d, outer, Erlang.erlang.«=:=/2», Term.true]
  · rfl

/-- The clause list of `with p1 <- s1, p2 <- s2 do b end`: the second
clause is the first's body. -/
theorem lower_with_two {s1 s2 b m1 m2 kd p1 p2 l1 rest : Term} {q1 n1 : Term}
    (hs : «lower/1» s1 = .ok (.tuple ⟨[.atom "ok", l1]⟩))
    (hrest : «lower/1» (Term.list [.tuple #[.atom "<-", m2, Term.list [p2, s2]],
      Term.list [.tuple #[kd, b]]]) = .ok (.tuple #[.atom "ok", rest]))
    (hcase : ∃ x c, rest = .tuple ⟨[.atom "case", x, c]⟩)
    (hq : «pattern/1» p1 = .ok (.tuple ⟨[.atom "ok", q1]⟩))
    (hn : Elixir.Burnish.Core.«names/2» q1 .nil = .ok n1)
    (hd : Elixir.Burnish.Core.«distinct?/1» n1 = .ok (.atom "true")) :
    «lower/1» (Term.list [.tuple #[.atom "<-", m1, Term.list [p1, s1]],
      .tuple #[.atom "<-", m2, Term.list [p2, s2]], Term.list [.tuple #[kd, b]]]) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "case", l1, .tuple #[.atom "match", q1, rest,
        .tuple #[.atom "subject"]]]]) := by
  obtain ⟨x, c, rfl⟩ := hcase
  rw [«lower/1».eq_def]
  simp only [Term.list] at hrest ⊢
  simp_all [«binding/4», «clause/3», «chained/1»]

theorem with_two_shape (s1 p1 s2 p2 b md m1 m2 kd : Term)
    (requires : «with_two_shape:requires/9» s1 p1 s2 p2 b md m1 m2 kd = .ok Term.true) :
    «with_two_shape:ensures/9» s1 p1 s2 p2 b md m1 m2 kd = .ok Term.true := by
  have hkd := key_of requires
  obtain ⟨r1, hs1⟩ := lower_returns s1
  obtain ⟨r2, hs2⟩ := lower_returns s2
  obtain ⟨rb, hb⟩ := lower_returns b
  obtain ⟨u1, hp1⟩ := pattern_returns p1
  obtain ⟨u2, hp2⟩ := pattern_returns p2
  simp only [«with_two_shape:ensures/9», «with_two_lowers?/9», hs1, hs2, hb, hp1, hp2, bind,
    Except.bind, pure, Except.pure]
  split
  · rename_i l1 l2 lb q1 q2
    rcases distinct_cases q1 with d1 | ⟨n1, hn1, hd1, d1⟩
    · simp [d1, Erlang.erlang.«not/1», Term.true]
    · rcases distinct_cases q2 with d2 | ⟨n2, hn2, hd2, d2⟩
      · simp [d1, d2, Erlang.erlang.«not/1», Term.true]
      · have inner := lower_with_clause (m := m2) hs2 hb hkd hp2 hn2 hd2
        have two := lower_with_two (m1 := m1) hs1 inner ⟨_, _, rfl⟩ hp1 hn1 hd1
        have outer : «lower/1» (.tuple #[.atom "with", md, Term.list [.tuple #[.atom "<-", m1,
            Term.list [p1, s1]], .tuple #[.atom "<-", m2, Term.list [p2, s2]],
            Term.list [.tuple #[kd, b]]]]) =
            .ok (.tuple #[.atom "ok", .tuple #[.atom "case", l1, .tuple #[.atom "match", q1,
              .tuple #[.atom "case", l2, .tuple #[.atom "match", q2, lb, .tuple #[.atom "subject"]]],
              .tuple #[.atom "subject"]]]]) := by
          rw [«lower/1».eq_def]
          simp only [Term.list] at two ⊢
          simp [two, «withed/2»]
        simp only [Term.list] at outer
        simp [d1, d2, outer, Erlang.erlang.«not/1», Erlang.erlang.«=:=/2», Term.true]
  · rfl
