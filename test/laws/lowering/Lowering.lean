module

public import Elixir.Burnish.Lower

@[expose] public section

/-!
What `Burnish.Lower.lower/1` does on any term, shared by the groups
that lower: it never raises (`lower_returns`), and from a canonical
term it builds a canonical one (`lower_canonical`), so `===` on what it
builds is Lean's equality.
-/

namespace Lowering

open Lynx
open Elixir.Burnish.Lower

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

/-- A form that runs a part in a scope of its own binds only where its
other parts do. -/
theorem binds_scope (s : String)
    (hs : s = "if" ∨ s = "unless" ∨ s = "->" ∨ s = "&&" ∨ s = "||" ∨ s = "and" ∨ s = "or")
    (md a b : Term) :
    «binds?/1» (.tuple ⟨[.atom s, md, .cons a (.cons b .nil)]⟩) = «binds?/1» a := by
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [«binds?/1».eq_def]; rfl)

theorem binds_pair (a b : Term) :
    «binds?/1» (.tuple ⟨[a, b]⟩) = Lynx.Except.orElse («binds?/1» a) («binds?/1» b) true := by
  rw [«binds?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

theorem binds_cons (a b : Term) :
    «binds?/1» (.cons a b) = Lynx.Except.orElse («binds?/1» a) («binds?/1» b) true := by
  rw [«binds?/1».eq_def]
  all_goals first | rfl | (split <;> simp_all)

-- A case per clause of `binds?/1`, more than Lean's default budget.
set_option maxHeartbeats 800000 in
/-- Whether code binds is a boolean on every term: an `or` over its parts. -/
theorem binds_bool (x : Term) : IsBool («binds?/1» x) := by
  induction x using «binds?/1».induct with
  | case1 => simp [«binds?/1», IsBool]
  | case2 => simp [«binds?/1», IsBool]
  | case3 md c cl ih => rw [binds_scope "if" (by decide)]; exact ih
  | case4 md c cl ih => rw [binds_scope "unless" (by decide)]; exact ih
  | case5 md h b ih => rw [binds_scope "->" (by decide)]; exact ih
  | case6 md a b ih => rw [binds_scope "&&" (by decide)]; exact ih
  | case7 md a b ih => rw [binds_scope "||" (by decide)]; exact ih
  | case8 md a b ih => rw [binds_scope "and" (by decide)]; exact ih
  | case9 md a b ih => rw [binds_scope "or" (by decide)]; exact ih
  | case10 form md args _ _ _ _ _ _ _ _ _ ihf iha =>
    have e : «binds?/1» (.tuple ⟨[form, md, args]⟩) =
        Lynx.Except.orElse («binds?/1» form) («binds?/1» args) true := by
      rw [«binds?/1».eq_def]
      split <;> simp_all
    rw [e]
    exact orElse_bool ihf iha
  | case11 a b iha ihb =>
    rw [binds_pair]
    exact orElse_bool iha ihb
  | case12 a b iha ihb =>
    rw [binds_cons]
    exact orElse_bool iha ihb
  | case13 =>
    rw [«binds?/1».eq_def]
    split <;> simp_all [IsBool, Term.false]

/-! Canonical terms, part by part. -/

@[simp] theorem canon_tuple (es : Array Term) :
    Term.Canonical (.tuple es) ↔ ∀ x ∈ es.toList, Term.Canonical x := by
  constructor
  · intro h
    cases h with
    | tuple _ hx => exact fun x m => hx x (Array.mem_def.mpr m)
  · exact fun h => .tuple _ fun x m => h x (Array.mem_def.mp m)

@[simp] theorem canon_cons (a b : Term) :
    Term.Canonical (.cons a b) ↔ Term.Canonical a ∧ Term.Canonical b := by
  constructor
  · intro h
    cases h with
    | cons _ _ ha hb => exact ⟨ha, hb⟩
  · exact fun ⟨ha, hb⟩ => .cons _ _ ha hb

@[simp] theorem canon_atom (s : String) : Term.Canonical (.atom s) := .atom s

@[simp] theorem canon_nil : Term.Canonical .nil := .nil

/-! `Burnish.Defaults.drop/1`, which `called/1` calls: it returns on
any term, and keeps a canonical term canonical, as what it builds is
parts of the term it was given. -/

section Defaults

open Elixir.Burnish.Defaults

theorem count_int (l : Term) (n : Int) :
    ∃ m : Int, «count/2» l (.integer n) = .ok (.integer m) := by
  induction l generalizing n with
  | cons a rest _ ih =>
    obtain ⟨m, h⟩ := ih (n + 1)
    exact ⟨m, by rw [«count/2».eq_def]; simpa [bind, Except.bind] using h⟩
  | _ => exact ⟨n, by rw [«count/2».eq_def]; rfl⟩

theorem default_bool (a d : Term) :
    ∃ b : Bool, «default?/2» a d = .ok (if b then .atom "true" else .atom "false") := by
  unfold «default?/2»
  split <;> exact ⟨_, rfl⟩

/-- What `cut/3` returns: no cut, or the list less one element. -/
abbrev Cut (l r : Term) : Prop :=
  r = .atom "error" ∨ ∃ rest, r = .tuple ⟨[.atom "ok", rest]⟩ ∧ (Term.Canonical l → Term.Canonical rest)

theorem cut_spec (l : Term) (i : Int) (d : Term) : ∃ r, «cut/3» l (.integer i) d = .ok r ∧ Cut l r := by
  induction l generalizing i with
  | cons a tl _ ih =>
    rw [«cut/3».eq_def]
    split
    · rename_i h _
      injection h with h1 h2
      subst h1 h2
      obtain ⟨b, hb⟩ := default_bool a d
      cases b <;> simp_all [Cut]
    · rename_i h _
      injection h with h1 h2
      subst h1 h2
      obtain ⟨r, hr, hc⟩ := ih (i - 1)
      simp only [bind, Except.bind, Erlang.erlang.«-/2_integers», hr]
      rcases hc with rfl | ⟨rest, rfl, hrest⟩
      · simp [Cut]
      · exact ⟨_, rfl, .inr ⟨_, rfl, fun h => by simp_all⟩⟩
    · simp_all
  | _ => exact ⟨.atom "error", by rw [«cut/3».eq_def]; split <;> simp_all, .inl rfl⟩

theorem entry_spec (a b c : Term) :
    «entry/3» a b c = .ok (.atom "error") ∨
      ∃ i d, «entry/3» a b c = .ok (.tuple ⟨[.atom "ok", .integer i, d]⟩) := by
  unfold «entry/3»
  split <;> simp

theorem dropped_spec (m n args : Term) (off : Int) :
    ∃ r, «dropped/4» m n args (.integer off) = .ok r ∧ Cut args r := by
  unfold «dropped/4»
  obtain ⟨k, hk⟩ := count_int args off
  rcases entry_spec m n (.integer k) with he | ⟨i, d, he⟩
  · exact ⟨_, by simp [hk, he], .inl rfl⟩
  · obtain ⟨r, hr, hc⟩ := cut_spec args (i - off) d
    exact ⟨r, by simp [hk, he, hr], hc⟩

/-- `drop/1` returns, and keeps a canonical term canonical. -/
theorem drop_spec (x : Term) : ∃ y, «drop/1» x = .ok y ∧ (Term.Canonical x → Term.Canonical y) := by
  unfold «drop/1»
  split
  · rename_i m n md args
    obtain ⟨r, hr, hc⟩ := dropped_spec m n args 0
    rcases hc with rfl | ⟨rest, rfl, hrest⟩
    · exact ⟨_, by simp [hr], id⟩
    · exact ⟨_, by simp [hr]; rfl, fun h => by simp_all⟩
  · rename_i m n md args
    obtain ⟨r, hr, hc⟩ := dropped_spec m n args 1
    rcases hc with rfl | ⟨rest, rfl, hrest⟩
    · exact ⟨_, by simp [hr], id⟩
    · exact ⟨_, by simp [hr]; rfl, fun h => by simp_all⟩
  · exact ⟨_, rfl, id⟩

end Defaults

/-! `Burnish.Fusion.fuse/1`, which `called/1` calls before `drop/1`: it
returns on any term, and keeps a canonical term canonical, as what it
builds is parts of the term it was given and atoms. Each helper returns
what it was given to pass on or `:error` (`Pass`), deciding by
patterns. -/

section Fusion
open Elixir.Burnish.Fusion

theorem fusion_atom_bool (x : Term) : IsBool (Erlang.erlang.«is_atom/1» x) := by
  unfold Erlang.erlang.«is_atom/1»; split <;> simp [IsBool]

/-- What a helper of `Burnish.Fusion` returns: what it was given, or `:error`. -/
abbrev Pass (found : Term) (r : Except Exception Term) : Prop :=
  r = .ok found ∨ r = .ok (.atom "error")

theorem atoms_pass (a b found : Term) : Pass found («atoms/3» a b found) := by
  unfold «atoms/3»
  rcases fusion_atom_bool a with ha | ha <;> rcases fusion_atom_bool b with hb | hb <;>
    simp [Lynx.Except.guard, Except.tryWith, Lynx.Except.andAlso_eq, ha, hb, Pass]

theorem one_pass (a found : Term) : Pass found («one/2» a found) := by
  unfold «one/2»; split <;> simp [Pass]

theorem named_pass (a found : Term) : Pass found («named/2» a found) := by
  unfold «named/2»; split <;> first | exact atoms_pass _ _ _ | simp [Pass]

theorem clauses_pass (cs found : Term) : Pass found («clauses/2» cs found) := by
  induction cs using «clauses/2».induct
  case case1 ih => rw [«clauses/2».eq_1]; exact ih
  case case2 h => rw [«clauses/2».eq_2 _ _ _ _ _ _ h]; simp [Pass]
  case case3 h1 h2 ih => rw [«clauses/2».eq_3 _ _ _ _ _ _ h2] <;> first | exact ih | exact h1
  case case4 => rw [«clauses/2».eq_4]; simp [Pass]
  case case5 => rw [«clauses/2».eq_5] <;> simp_all [Pass]

/-- `holes/2` returns, whatever the code. -/
theorem holes_returns (x acc : Term) : ∃ v, «holes/2» x acc = .ok v := by
  induction x, acc using «holes/2».induct with
  | case1 => exact ⟨_, by rw [«holes/2».eq_1]; rfl⟩
  | case2 => exact ⟨_, by rw [«holes/2».eq_2] <;> first | rfl | assumption⟩
  | case3 => exact ⟨_, by rw [«holes/2».eq_3] <;> first | rfl | assumption⟩
  | case4 _ _ _ _ h1 h2 h3 ih2 ih1 =>
    obtain ⟨v, hv⟩ := ih2
    obtain ⟨w, hw⟩ := ih1 v
    exact ⟨w, by rw [«holes/2».eq_4] <;> first | exact h1 | exact h2 | exact h3 | simp [hv, hw]⟩
  | case5 _ _ _ ih2 ih1 | case6 _ _ _ ih2 ih1 =>
    obtain ⟨v, hv⟩ := ih2
    obtain ⟨w, hw⟩ := ih1 v
    exact ⟨w, by first | (rw [«holes/2».eq_5]; simp [hv, hw]) | (rw [«holes/2».eq_6]; simp [hv, hw])⟩
  | case7 => exact ⟨_, by rw [«holes/2».eq_7] <;> first | rfl | assumption⟩

theorem first_only_pass (r found : Term) : Pass found («first_only/2» r found) := by
  unfold «first_only/2»; split <;> simp [Pass]

theorem unary_pass (f found : Term) : Pass found («unary/2» f found) := by
  unfold «unary/2»
  split
  · exact clauses_pass _ _
  · rcases one_pass _ found with h | h <;> rw [h] <;> simp only [bind, Except.bind]
    · exact named_pass _ _
    · exact Or.elim (named_pass _ _) Or.inr Or.inr
  · next body _ =>
    obtain ⟨v, hv⟩ := holes_returns body (.atom "none")
    simp only [hv, bind, Except.bind]
    exact first_only_pass _ _
  · simp [Pass]

theorem empty_pass (e found : Term) : Pass found («empty_map/2» e found) := by
  unfold «empty_map/2»; split <;> simp [Pass]

/-- What `mapped/1` returns: `:error`, or a triple whose last two are
parts of the code. -/
abbrev Mapped (c r : Term) : Prop :=
  ∀ tag xs f, r = .tuple #[.atom tag, xs, f] → Term.Canonical c → Term.Canonical xs ∧ Term.Canonical f

theorem mapped_spec (c : Term) : ∃ r, «mapped/1» c = .ok r ∧ Mapped c r := by
  unfold «mapped/1»
  split
  · next _ _ _ xs f =>
    rcases unary_pass f (.tuple #[.atom "call", xs, f]) with h | h <;> refine ⟨_, h, ?_⟩ <;>
      intro tag xs' f' e hc <;> simp_all
  · next _ xs _ _ _ f =>
    rcases unary_pass f (.tuple #[.atom "pipe", xs, f]) with h | h <;> refine ⟨_, h, ?_⟩ <;>
      intro tag xs' f' e hc <;> simp_all
  · exact ⟨_, rfl, fun _ _ _ e => by simp at e⟩

theorem empty_mapped (e c r : Term) (h : Mapped c r) :
    ∃ r', «empty_map/2» e r = .ok r' ∧ Mapped c r' := by
  rcases empty_pass e r with h' | h'
  · exact ⟨_, h', h⟩
  · exact ⟨_, h', fun _ _ _ e => by simp at e⟩

theorem fused_goal {c r new md code : Term} (hm : Mapped c r)
    (hk : Term.Canonical code → Term.Canonical new ∧ Term.Canonical md ∧ Term.Canonical c) :
    ∃ y, «fused/4» r new md code = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  unfold «fused/4»
  split
  all_goals first
    | exact ⟨_, rfl, id⟩
    | exact ⟨_, rfl, fun hx => by have := hk hx; have := hm _ _ _ rfl this.2.2; simp_all [Term.list]⟩

theorem piped_goal {c r new pipe md code : Term} (hm : Mapped c r)
    (hk : Term.Canonical code → Term.Canonical new ∧ Term.Canonical pipe ∧ Term.Canonical md ∧ Term.Canonical c) :
    ∃ y, «piped/5» r new pipe md code = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  unfold «piped/5»
  split
  all_goals first
    | exact ⟨_, rfl, id⟩
    | exact ⟨_, rfl, fun hx => by have := hk hx; have := hm _ _ _ rfl this.2.2.2; simp_all [Term.list]⟩

theorem bind_mapped {c : Term} {k : Term → Except Exception Term} {P : Term → Prop}
    (h : ∀ r, Mapped c r → ∃ y, k r = .ok y ∧ P y) : ∃ y, («mapped/1» c >>= k) = .ok y ∧ P y := by
  obtain ⟨r, hr, hm⟩ := mapped_spec c
  simpa [hr] using h r hm

theorem bind_empty {c e r : Term} {k : Term → Except Exception Term} {P : Term → Prop} (hm : Mapped c r)
    (h : ∀ r', Mapped c r' → ∃ y, k r' = .ok y ∧ P y) : ∃ y, («empty_map/2» e r >>= k) = .ok y ∧ P y := by
  obtain ⟨r', he, hm'⟩ := empty_mapped e c r hm
  simpa [he] using h r' hm'

theorem plain_pass (n found : Term) : Pass found («plain/2» n found) := by
  unfold «plain/2»
  split <;> simp [Pass]

theorem distinct_pass (x i found : Term) : Pass found («distinct/3» x i found) := by
  unfold «distinct/3»
  split
  · simp [Pass]
  · simp only [Lynx.Except.guard, Erlang.erlang.«=:=/2»]
    split
    · simp [Pass]
    · rcases plain_pass i found with h | h <;> simp only [h, bind, Except.bind]
      · exact plain_pass x found
      · rcases plain_pass x (.atom "error") with h' | h' <;> simp [Pass, h']

/-- The `fn` of two arguments `pair/5` builds. -/
abbrev pairTerm (m a x i b : Term) : Term :=
  .tuple #[.atom "fn", m, Term.list [.tuple #[.atom "->", a, Term.list [Term.list [x, i], b]]]]

theorem pair_pass (m a x i b : Term) : Pass (pairTerm m a x i b) («pair/5» m a x i b) := by
  unfold «pair/5»
  split
  · next x xm xc i im ic =>
    rcases fusion_atom_bool x with h1 | h1 <;> rcases fusion_atom_bool xc with h2 | h2 <;>
      rcases fusion_atom_bool i with h3 | h3 <;> rcases fusion_atom_bool ic with h4 | h4 <;>
      simp only [Lynx.Except.guard, Lynx.Except.andAlso_eq, h1, h2, h3, h4] <;>
      first | exact distinct_pass _ _ _ | simp [Pass]
  · simp [Pass]

theorem pairless_spec (f : Term) :
    ∃ g, «pairless/1» f = .ok g ∧ (Term.Canonical f → Term.Canonical g) := by
  unfold «pairless/1»
  split
  all_goals first
    | exact ⟨_, rfl, fun _ => Term.Canonical.atom _⟩
    | (rcases pair_pass .. with h | h <;> refine ⟨_, h, fun hf => ?_⟩
       · simp_all [Term.list]
       · exact Term.Canonical.atom _)

theorem with_index_spec (c : Term) : ∃ r, «with_index/1» c = .ok r ∧ Mapped c r := by
  unfold «with_index/1»
  split
  · exact ⟨_, rfl, fun tag xs f e hc => by simp_all⟩
  · exact ⟨_, rfl, fun tag xs f e hc => by simp_all⟩
  · exact ⟨_, rfl, fun _ _ _ e => by simp at e⟩

theorem proper_pass (xs found : Term) : Pass found («proper/2» xs found) := by
  induction xs with
  | cons x rest _ ih =>
    rw [«proper/2».eq_def]
    split
    · simp [Pass]
    · next h => simp only [Term.cons.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ih
    · simp at *
    · simp [Pass]
  | _ => rw [«proper/2».eq_def]; split <;> simp_all [Pass]

theorem nonempty_pass (p found : Term) : Pass found («nonempty/2» p found) := by
  induction p using «nonempty/2».induct with
  | case1 _ _ ih => rw [«nonempty/2».eq_1]; exact ih
  | _ => rw [«nonempty/2».eq_def]; split <;> simp_all [Pass]

theorem list_pass (xs found : Term) : Pass found («list/2» xs found) := by
  unfold «list/2»
  split
  all_goals first
    | exact proper_pass _ _
    | exact nonempty_pass _ _
    | simp [Pass]

theorem listed_mapped (c r : Term) (h : Mapped c r) : ∃ r', «listed/1» r = .ok r' ∧ Mapped c r' := by
  unfold «listed/1»
  split
  · rcases list_pass _ _ with h' | h'
    · exact ⟨_, h', h⟩
    · exact ⟨_, h', fun _ _ _ e => by simp at e⟩
  · exact ⟨_, rfl, h⟩

theorem indexed_goal {c f r g md code : Term} (hm : Mapped c r) (hg : Term.Canonical f → Term.Canonical g)
    (hk : Term.Canonical code → Term.Canonical md ∧ Term.Canonical c ∧ Term.Canonical f) :
    ∃ y, «indexed/4» r g md code = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  unfold «indexed/4»
  split
  all_goals first
    | exact ⟨_, rfl, id⟩
    | exact ⟨_, rfl, fun hx => by
        obtain ⟨hmd, hc, hf⟩ := hk hx; have := hm _ _ _ rfl hc; have := hg hf; simp_all [Term.list]⟩

theorem piped_indexed_goal {c f r g pipe md code : Term} (hm : Mapped c r)
    (hg : Term.Canonical f → Term.Canonical g)
    (hk : Term.Canonical code → Term.Canonical pipe ∧ Term.Canonical md ∧ Term.Canonical c ∧ Term.Canonical f) :
    ∃ y, «piped_indexed/5» r g pipe md code = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  unfold «piped_indexed/5»
  split
  all_goals first
    | exact ⟨_, rfl, id⟩
    | exact ⟨_, rfl, fun hx => by
        obtain ⟨hp, hmd, hc, hf⟩ := hk hx; have := hm _ _ _ rfl hc; have := hg hf; simp_all [Term.list]⟩

theorem indexed_step {c f md code : Term}
    (hk : Term.Canonical code → Term.Canonical md ∧ Term.Canonical c ∧ Term.Canonical f) :
    ∃ y, («with_index/1» c >>= fun r => «listed/1» r >>= fun r' => «pairless/1» f >>= fun g =>
      «indexed/4» r' g md code) = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  obtain ⟨r, hr, hm⟩ := with_index_spec c
  obtain ⟨r', hr', hm'⟩ := listed_mapped c r hm
  obtain ⟨g, hg, hcg⟩ := pairless_spec f
  simpa [hr, hr', hg] using indexed_goal hm' hcg hk

theorem piped_indexed_step {c f pipe md code : Term}
    (hk : Term.Canonical code → Term.Canonical pipe ∧ Term.Canonical md ∧ Term.Canonical c ∧ Term.Canonical f) :
    ∃ y, («with_index/1» c >>= fun r => «listed/1» r >>= fun r' => «pairless/1» f >>= fun g =>
      «piped_indexed/5» r' g pipe md code) = .ok y ∧ (Term.Canonical code → Term.Canonical y) := by
  obtain ⟨r, hr, hm⟩ := with_index_spec c
  obtain ⟨r', hr', hm'⟩ := listed_mapped c r hm
  obtain ⟨g, hg, hcg⟩ := pairless_spec f
  simpa [hr, hr', hg] using piped_indexed_goal hm' hcg hk

/-- `fuse/1` returns, and keeps a canonical term canonical. -/
theorem fuse_spec (x : Term) : ∃ y, «fuse/1» x = .ok y ∧ (Term.Canonical x → Term.Canonical y) := by
  unfold «fuse/1»
  split
  all_goals first
    | exact ⟨_, rfl, id⟩
    | exact bind_mapped fun r hm => fused_goal hm (fun hx => by simp_all [Term.list])
    | exact bind_mapped fun r hm => piped_goal hm (fun hx => by simp_all [Term.list])
    | exact bind_mapped fun r hm => bind_empty hm fun r' hm' => by
        simp only [«map_new/2», pure_bind]
        exact fused_goal hm' (fun hx => by simp_all [Term.list])
    | exact bind_mapped fun r hm => bind_empty hm fun r' hm' => by
        simp only [«map_new/2», pure_bind]
        exact piped_goal hm' (fun hx => by simp_all [Term.list])
    | exact indexed_step (fun hx => by simp_all)
    | exact piped_indexed_step (fun hx => by simp_all)

end Fusion

/-- `called/1`, the call `opaque/1` and `scope/2` lower code to,
returns, and keeps a canonical term canonical. -/
theorem called_spec (x : Term) : ∃ y, «called/1» x = .ok y ∧ (Term.Canonical x → Term.Canonical y) := by
  unfold «called/1»
  obtain ⟨z, hz, hcz⟩ := fuse_spec x
  obtain ⟨y, hy, hcy⟩ := drop_spec z
  exact ⟨y, by simp [hz, hy], fun h => hcy (hcz h)⟩

/-! `Burnish.Core.boolean?/1`, which `lower/1` asks of a `case`'s
subject. -/

section Core

open Elixir.Burnish.Core

theorem core_andAlso_bool {a b : Except Exception Term} {bb : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.andAlso a b bb) := by
  rcases ha with rfl | rfl
  · simpa [Lynx.Except.andAlso_eq, bind, Except.bind, Term.true] using hb
  · simp [IsBool, Lynx.Except.andAlso_eq]

theorem core_arity_returns (l : Term) : ∃ i : Int, «arity/1» l = .ok (.integer i) := by
  induction l using «arity/1».induct with
  | case1 _ args ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rw [«arity/1».eq_def]; simp [hi]⟩
  | case2 l nc =>
    refine ⟨0, ?_⟩
    rw [«arity/1».eq_def]
    split
    · exact (nc _ _ rfl).elim
    · rfl

theorem core_member_bool (v : Term) (l : List Term) :
    IsBool (Erlang.lists.«member/2» v (Term.list l)) := by
  rw [Erlang.lists.«member/2_list»]
  split <;> simp [IsBool, Term.true, Term.false]

theorem core_literal_pattern_bool (args : Term) : IsBool («literal_pattern?/1» args) := by
  unfold «literal_pattern?/1»
  split
  · unfold «literal_binary?/1»
    split <;> (unfold Erlang.erlang.«is_binary/1»; split <;> simp [IsBool, Term.true, Term.false])
  · simp [IsBool, pure, Except.pure, Term.false]

theorem core_returns_bool (c : Term) : IsBool («returns_boolean?/1» c) := by
  unfold «returns_boolean?/1»
  split
  · rename_i args
    obtain ⟨i, hi⟩ := core_arity_returns args
    simp only [hi, bind, Except.bind]
    rcases core_member_bool (Term.tuple #[_, _, .integer i]) [_, _, _] with h | h <;> rw [h]
    · exact core_literal_pattern_bool _
    · exact core_member_bool _ _
  · rename_i args _
    obtain ⟨i, hi⟩ := core_arity_returns args
    simp only [hi, bind, Except.bind]
    exact core_member_bool _ _
  · simp [IsBool, pure, Except.pure]

/-- `boolean?/1` answers with a boolean on any term. -/
theorem boolean_bool (x : Term) : IsBool («boolean?/1» x) := by
  induction x using «boolean?/1».induct with
  | case1 value =>
    simp only [«boolean?/1»]
    unfold Erlang.erlang.«is_boolean/1»
    split <;> simp [IsBool]
  | case2 a b | case3 a b | case4 a => simp [«boolean?/1», IsBool, pure, Except.pure]
  | case5 a b iha ihb | case6 a b iha ihb =>
    simpa [«boolean?/1»] using core_andAlso_bool (bb := true) iha ihb
  | case7 c t e iht ihe => simpa [«boolean?/1»] using core_andAlso_bool (bb := true) iht ihe
  | case8 code => simpa [«boolean?/1»] using core_returns_bool code
  | case9 a b | case10 a b | case11 a b | case12 a b =>
    simp [«boolean?/1», IsBool, pure, Except.pure]
  | case13 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 =>
    unfold «boolean?/1»
    split
    all_goals first
      | exact (n1 _ rfl).elim | exact (n2 _ _ rfl).elim | exact (n3 _ _ rfl).elim
      | exact (n4 _ rfl).elim | exact (n5 _ _ rfl).elim | exact (n6 _ _ rfl).elim
      | exact (n7 _ _ _ rfl).elim | exact (n8 _ rfl).elim
      | exact (n9 _ _ rfl).elim | exact (n10 _ _ rfl).elim | exact (n11 _ _ rfl).elim
      | exact (n12 _ _ rfl).elim
      | simp [IsBool, pure, Except.pure]

theorem names_returns (p acc : Term) : Returns («names/2» p acc) := by
  induction p, acc using «names/2».induct with
  | case1 acc v => rw [«names/2».eq_def]; simp
  | case2 acc ph pt ih1 ih2 =>
    rw [«names/2».eq_def]
    exact ret_bind ih1 fun r => ih2 r
  | case3 acc pl ih => rw [«names/2».eq_def]; exact ih
  | case4 acc p n1 n2 n3 =>
    rw [«names/2».eq_def]
    split
    · exact (n1 _ rfl).elim
    · exact (n2 _ _ rfl).elim
    · exact (n3 _ rfl).elim
    · simp

theorem orElse_any_bool {a b : Except Exception Term} {bb : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.orElse a b bb) := by
  rcases ha with rfl | rfl
  · simp [IsBool, Lynx.Except.orElse_eq]
  · simpa [Lynx.Except.orElse_eq] using hb

theorem exact_bool (a b : Term) : IsBool (Erlang.erlang.«=:=/2» a b) := by
  unfold Erlang.erlang.«=:=/2»
  split <;> simp [IsBool, Term.true, Term.false]

theorem member_bool' (n l : Term) : IsBool («member?/2» n l) := by
  induction l using «member?/2».induct with
  | case1 o rest ih =>
    rw [«member?/2».eq_def]
    exact orElse_any_bool (exact_bool _ _) ih
  | case2 l n1 =>
    rw [«member?/2».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · simp [IsBool]

theorem distinct_returns (l : Term) : Returns («distinct?/1» l) := by
  induction l using «distinct?/1».induct with
  | case1 o rest ih =>
    rw [«distinct?/1».eq_def]
    rcases member_bool' o rest with h | h <;> simp [h, bind, Except.bind]
    exact ih
  | case2 l n1 =>
    rw [«distinct?/1».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · simp

theorem boolean_returns (x : Term) : Returns («boolean?/1» x) := by
  rcases boolean_bool x with h | h <;> simp [h]

end Core

theorem opaque_returns (x : Term) : Returns («opaque/1» x) := by
  unfold «opaque/1»
  obtain ⟨y, hy, _⟩ := called_spec x
  rcases binds_bool x with h | h <;> simp [h, hy]

theorem literal_returns (v : Term) : Returns («literal/1» v) := by
  unfold «literal/1»
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»,
    Erlang.erlang.«=:=/2»]
  all_goals first
    | exact opaque_returns _
    | (split <;> simp <;> first | exact returns_ok _ | exact opaque_returns _)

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

/-- The guard of a `case` clause, that its pattern is an atom, a binary
or `[]`. -/
abbrev exactGuard (v : Term) : Except Exception Term :=
  Lynx.Except.orElse (Erlang.erlang.«is_atom/1» v)
    (Lynx.Except.orElse (Erlang.erlang.«is_binary/1» v) (Erlang.erlang.«=:=/2» v .nil))

/-- What a `case` clause's guard, that its pattern is an atom, a binary
or `[]`, decides. -/
def atomOrBinary : Term → Term
  | .atom _ => .atom "true"
  | .bitstring _ 0 _ => .atom "true"
  | .nil => .atom "true"
  | _ => .atom "false"

theorem atom_or_binary_eq (v : Term) : exactGuard v = .ok (atomOrBinary v) := by
  unfold atomOrBinary
  cases v <;> simp [exactGuard, Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»,
    Erlang.erlang.«=:=/2»]
  all_goals (split <;> simp_all)

/-- An atom or a bitstring is canonical. -/
theorem canonical_of_atomOrBinary {v : Term} (h : atomOrBinary v = .atom "true") :
    Term.Canonical v := by
  unfold atomOrBinary at h
  split at h <;> first | constructor | simp at h

theorem atom_or_binary_returns (v : Term) : Returns (exactGuard v) :=
  ⟨_, atom_or_binary_eq v⟩

theorem atoms_true {x y : Term}
    (h : Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» x) (Erlang.erlang.«is_atom/1» y) =
      .ok (.atom "true")) : ∃ s, x = .atom s := by
  cases x <;> simp [Erlang.erlang.«is_atom/1»] at h ⊢

theorem wildcard_bool (p : Term) : IsBool («wildcard?/1» p) := by
  unfold «wildcard?/1»
  dsimp only
  split
  · next n _ c =>
    obtain ⟨v, hv⟩ := atoms_returns n c
    rw [hv, Lynx.Except.guard_ok]
    split
    · obtain ⟨s, rfl⟩ := atoms_true hv
      rcases readable_bool s with h | h <;> simp [h, IsBool]
    · simp [IsBool]
  · simp [IsBool]

theorem wildcard_returns (p : Term) : Returns («wildcard?/1» p) := by
  rcases wildcard_bool p with h | h <;> simp [h]

theorem variable_returns (s : String) (context : Term) :
    Returns («variable/2» (.atom s) context) := by
  unfold «variable/2»
  split
  · obtain ⟨r, hr⟩ := readable_returns s
    rw [hr, Lynx.Except.ok_bind]
    dsimp only
    exact ret_guard (by simp) (fun _ => by simp) (by simp)
  · simp

/-! Patterns, and the helpers that build `case`s and `with`s from what
`lower/1` gave. -/

theorem literal_pattern_returns (v : Term) : Returns («literal_pattern/1» v) := by
  unfold «literal_pattern/1»
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»,
    Erlang.erlang.«=:=/2»]
  all_goals first
    | exact returns_ok _
    | (split <;> simp)

theorem variable_pattern_returns (s : String) : Returns («variable_pattern/1» (.atom s)) := by
  unfold «variable_pattern/1»
  split <;> exact returns_ok _

theorem pattern_returns (p : Term) : Returns («pattern/1» p) := by
  induction p using «pattern/1».induct with
  | case1 md v ih => rw [«pattern/1».eq_1]; exact ih
  | case2 md els ih =>
    rw [«pattern/1».eq_2]
    exact ret_bind ih fun r => by split <;> simp
  | case3 name md ctx n1 n2 =>
    rw [«pattern/1».eq_3 _ _ _ n1 n2]
    cases name <;> simp [Erlang.erlang.«is_atom/1»]
    split <;> first | exact variable_pattern_returns _ | simp
  | case4 a b iha ihb =>
    rw [«pattern/1».eq_4]
    exact ret_bind iha fun _ => ret_bind ihb fun _ => by split <;> simp
  | case5 md h t ihh iht =>
    rw [«pattern/1».eq_5]
    exact ret_bind ihh fun _ => ret_bind iht fun _ => by split <;> simp
  | case6 h t n ihh iht =>
    rw [«pattern/1».eq_6 _ _ n]
    exact ret_bind ihh fun _ => ret_bind iht fun _ => by split <;> simp
  | case7 v n1 n2 n3 n4 n5 n6 =>
    rw [«pattern/1».eq_7 _ n1 n2 n3 n4 n5 n6]
    exact literal_pattern_returns v

theorem literal_pattern_canonical {v q : Term} (hv : Term.Canonical v)
    (h : «literal_pattern/1» v = .ok (.tuple ⟨[.atom "ok", q]⟩)) : Term.Canonical q := by
  unfold «literal_pattern/1» at h
  cases v <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»,
    Erlang.erlang.«=:=/2»] at h
  all_goals first
    | (subst h; simp [hv])
    | (split at h <;> simp at h <;> (subst h; simp [hv]))

theorem variable_pattern_canonical {s : String} {q : Term}
    (h : «variable_pattern/1» (.atom s) = .ok (.tuple ⟨[.atom "ok", q]⟩)) : Term.Canonical q := by
  unfold «variable_pattern/1» at h
  split at h <;> simp at h <;> (subst h; simp)

theorem pattern_canonical (p : Term) :
    Term.Canonical p → ∀ q, «pattern/1» p = .ok (.tuple ⟨[.atom "ok", q]⟩) → Term.Canonical q := by
  induction p using «pattern/1».induct with
  | case1 md v ih =>
    intro hc q h
    rw [«pattern/1».eq_1] at h
    exact ih (by simp_all) q h
  | case2 md els ih =>
    intro hc q h
    rw [«pattern/1».eq_2] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (simp at h; done) | (simp at h; subst h; simp_all)
  | case3 name md ctx n1 n2 =>
    intro hc q h
    rw [«pattern/1».eq_3 _ _ _ n1 n2] at h
    cases name <;> simp [Erlang.erlang.«is_atom/1»] at h
    split at h
    · exact variable_pattern_canonical h
    · simp at h
  | case4 a b iha ihb =>
    intro hc q h
    rw [«pattern/1».eq_4] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (simp at h; done) | (simp at h; subst h; simp_all)
  | case5 md hd tl ihh iht =>
    intro hc q h
    rw [«pattern/1».eq_5] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (simp at h; done) | (simp at h; subst h; simp_all)
  | case6 hd tl n ihh iht =>
    intro hc q h
    rw [«pattern/1».eq_6 _ _ n] at h
    simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (simp at h; done) | (simp at h; subst h; simp_all)
  | case7 v n1 n2 n3 n4 n5 n6 =>
    intro hc q h
    rw [«pattern/1».eq_7 _ n1 n2 n3 n4 n5 n6] at h
    exact literal_pattern_canonical hc h

theorem clause_returns (p b r : Term) : Returns («clause/3» p b r) := by
  unfold «clause/3»
  split
  · exact ret_bind (pattern_returns p) fun _ => by
      split
      · exact ret_bind (names_returns _ _) fun _ => ret_bind (distinct_returns _) fun _ => by
          split <;> simp
      · simp
  · simp

/-- What `clause/3` built from canonical parts is canonical. -/
theorem clause_canonical {p b r t : Term} (hp : Term.Canonical p) (hb : Term.Canonical b)
    (hr : ∀ t', r = .tuple ⟨[.atom "ok", t']⟩ → Term.Canonical t')
    (h : «clause/3» p b r = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  have hq := pattern_canonical p hp
  unfold «clause/3» at h
  split at h
  · simp only [bind, Except.bind] at h
    repeat' split at h
    all_goals first | (simp at h; done) | (simp at h; subst h; simp_all)
  · simp at h

theorem matched_returns (code s p1 b1 p2 b2 : Term) :
    Returns («matched/6» code s p1 b1 p2 b2) := by
  unfold «matched/6»
  exact ret_bind (clause_returns _ _ _) fun _ => ret_bind (clause_returns _ _ _) fun _ => by
    split
    · simp
    · exact opaque_returns _

theorem binding_returns (k p s t : Term) : Returns («binding/4» k p s t) := by
  unfold «binding/4»
  split
  · exact ret_bind (clause_returns _ _ _) fun _ => by split <;> simp
  · simp

theorem chained_returns (t : Term) : Returns («chained/1» t) := by
  unfold «chained/1»
  split <;> simp

theorem withed_returns (r code : Term) : Returns («withed/2» r code) := by
  unfold «withed/2»
  split
  · simp
  · exact opaque_returns _

/-- Code in a scope of its own that lowers anywhere lowers to the same. -/
@[simp] theorem scope_ok (t c : Term) :
    «scope/2» (.tuple #[.atom "ok", t]) c = .ok (.tuple #[.atom "ok", t]) := by
  unfold «scope/2»; rfl

/-- Code in a scope of its own lowers, to what it lowers to anywhere or
to a call. -/
theorem scope_returns (r c : Term) : Returns («scope/2» r c) := by
  unfold «scope/2»
  split
  · exact returns_ok _
  · obtain ⟨y, hy, -⟩ := called_spec c
    simp [hy, bind, Except.bind, pure, Except.pure]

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
  | (apply ret_bind (boolean_returns _))
  | (apply ret_bind (wildcard_returns _))
  | (apply ret_guard (atom_or_binary_returns _))
  | (apply ret_bind (scope_returns _ _))
  | exact matched_returns _ _ _ _ _ _
  | exact binding_returns _ _ _ _
  | (apply ret_bind (chained_returns _))
  | exact withed_returns _ _
  | (apply ret_bind; from_ih $ih)
  | intro _
  | split))

-- A case per clause of `lower/1`, more than Lean's default budget.
set_option maxHeartbeats 800000 in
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

theorem atoms_both {x y : Term}
    (h : Lynx.Except.andAlso (Erlang.erlang.«is_atom/1» x) (Erlang.erlang.«is_atom/1» y) =
      .ok (.atom "true")) : (∃ s, x = .atom s) ∧ ∃ c, y = .atom c := by
  cases x <;> cases y <;> simp [Erlang.erlang.«is_atom/1»] at h ⊢

/-! Lowering keeps terms canonical. -/

theorem opaque_canonical {x t : Term} (hx : Term.Canonical x)
    (h : «opaque/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «opaque/1» at h
  obtain ⟨y, hy, hc⟩ := called_spec x
  rcases binds_bool x with hb | hb <;> simp [hb, hy] at h
  subst h
  simp [hc hx]

theorem literal_canonical {x t : Term} (hx : Term.Canonical x)
    (h : «literal/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «literal/1» at h
  cases x <;> simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«is_atom/1», Erlang.erlang.«is_binary/1»] at h
  all_goals first
    | exact opaque_canonical hx h
    | (subst h; simp [hx])
    | (split at h <;> simp at h <;>
        first | exact opaque_canonical hx h | (subst h; simp [hx]))

theorem variable_canonical {s : String} {c t : Term}
    (h : «variable/2» (.atom s) c = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «variable/2» at h
  split at h
  · rcases readable_bool s with hr | hr <;>
      simp [hr, Term.isMember, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp
  · simp at h

/-- What code in a scope of its own lowers to is canonical: what it
lowers to anywhere, or a call of it with its defaults dropped. -/
theorem scope_canonical {r c t : Term} (hc : Term.Canonical c)
    (hr : ∀ t', r = .tuple ⟨[.atom "ok", t']⟩ → Term.Canonical t')
    (h : «scope/2» r c = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «scope/2» at h
  split at h
  · rename_i t'
    simp only [pure, Except.pure, Except.ok.injEq, Term.tuple.injEq] at h
    simp at h
    subst h
    exact hr _ rfl
  · obtain ⟨y, hy, hcy⟩ := called_spec c
    simp [hy, Except.bind, pure, Except.pure] at h
    subst h
    simp [hcy hc]

theorem matched_canonical {code s p1 b1 p2 b2 t : Term} (hcode : Term.Canonical code)
    (hs : Term.Canonical s) (hp1 : Term.Canonical p1) (hb1 : Term.Canonical b1)
    (hp2 : Term.Canonical p2) (hb2 : Term.Canonical b2)
    (h : «matched/6» code s p1 b1 p2 b2 = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «matched/6» at h
  obtain ⟨r2, hr2⟩ := clause_returns p2 b2 (.tuple #[.atom "ok", .tuple #[.atom "fail"]])
  have c2 : ∀ t', r2 = .tuple ⟨[.atom "ok", t']⟩ → Term.Canonical t' := fun t' e =>
    clause_canonical hp2 hb2 (fun x ex => by simp at ex; subst ex; simp) (e ▸ hr2)
  obtain ⟨r1, hr1⟩ := clause_returns p1 b1 r2
  have c1 : ∀ t', r1 = .tuple ⟨[.atom "ok", t']⟩ → Term.Canonical t' := fun t' e =>
    clause_canonical hp1 hb1 c2 (e ▸ hr1)
  rw [hr2] at h
  simp only [bind, Except.bind, hr1] at h
  split at h
  · simp at h; subst h; simp_all
  · exact opaque_canonical hcode h

theorem binding_canonical {k p s t r : Term} (hp : Term.Canonical p) (hs : Term.Canonical s)
    (ht : Term.Canonical t)
    (h : «binding/4» k p s t = .ok (.tuple ⟨[.atom "ok", r]⟩)) : Term.Canonical r := by
  unfold «binding/4» at h
  split at h
  · obtain ⟨c, hc⟩ := clause_returns p t (.tuple #[.atom "ok", .tuple #[.atom "subject"]])
    have cc : ∀ t', c = .tuple ⟨[.atom "ok", t']⟩ → Term.Canonical t' := fun t' e =>
      clause_canonical hp ht (fun x ex => by simp at ex; subst ex; simp) (e ▸ hc)
    simp only [bind, Except.bind, hc] at h
    split at h
    · simp at h; subst h; simp_all
    · simp at h
  · simp at h

theorem withed_canonical {r code t : Term} (hcode : Term.Canonical code)
    (hr : ∀ x, r = .tuple ⟨[.atom "ok", x]⟩ → Term.Canonical x)
    (h : «withed/2» r code = .ok (.tuple ⟨[.atom "ok", t]⟩)) : Term.Canonical t := by
  unfold «withed/2» at h
  split at h
  · simp at h; subst h; exact hr _ rfl
  · exact opaque_canonical hcode h

/-- A clause of `lower/1` that returned: what it built is canonical, its
parts canonical as parts of a canonical term or by `ih`. -/
macro "canonical_clause" h:ident : tactic => `(tactic| (
  try simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  try simp only [atom_or_binary_eq, Lynx.Except.guard_ok] at $h:ident
  repeat' split at $h:ident
  all_goals first
    | exact opaque_canonical (by assumption) $h
    | exact literal_canonical (by assumption) $h
    | (refine matched_canonical (by assumption) ?_ ?_ ?_ ?_ ?_ $h)
    | (refine binding_canonical ?_ ?_ ?_ $h)
    | (refine withed_canonical (by assumption) ?_ $h; intro _ e; subst e; simp_all)
    | (simp at $h:ident; done)
    | (simp at $h:ident; subst $h; simp_all [canonical_of_atomOrBinary])
  all_goals (try (repeat' (first
    | (refine scope_canonical ?_ ?_ (by assumption) <;> simp_all; done)
    | (simp_all; done)
    | refine ⟨?_, ?_⟩)))))

set_option maxHeartbeats 4000000 in
theorem lower_canonical (x : Term) :
    Term.Canonical x → ∀ t, «lower/1» x = .ok (.tuple ⟨[.atom "ok", t]⟩) → Term.Canonical t := by
  induction x using «lower/1».induct with
  | case1 m v ih =>
    intro hc t h
    rw [«lower/1».eq_def] at h
    simp only at h
    exact ih (by simp_all) t h
  | case2 x nb ih =>
    intro hc t h
    rw [«lower/1».eq_def] at h
    split at h
    · exact (nb _ _ rfl).elim
    · dsimp only at h
      split at h
      · next n md c _ =>
        obtain ⟨v, hv⟩ := atoms_returns n c
        rw [hv, Lynx.Except.guard_ok] at h
        split at h
        · obtain ⟨⟨s, rfl⟩, -⟩ := atoms_both hv
          exact variable_canonical h
        · clear hv
          try dsimp only at h
          split at h <;> (try injections) <;> (try injections) <;> (try subst_vars) <;>
            (try simp only at ih) <;> canonical_clause h
      · try dsimp only at h
        split at h <;> (try subst_vars) <;> (try simp only at ih) <;> canonical_clause h

end Lowering
