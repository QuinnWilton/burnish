module

public import Elixir.Burnish.Core
public import Elixir.Burnish.Test.Outcome

@[expose] public section

/-!
What `Burnish.Core` means, as Lynx translates it.

`eval/3` threads a state through evaluation and returns a result
paired with the state after it. Every compound form takes one shape:
evaluate an operand, go on with its value and the state after it if it
returned, and pass anything else (a raise) on untouched. `andThen` is
that shape. The `eval_*` lemmas state each form with it, so no later
proof takes the translation apart again.

The proof that evaluation never exhausts rests on them, and the laws of
every group that reasons about `Burnish.Core` build on these. The
soundness of the analyses (in `Analyses`) and congruence with the
checker are proved outside this file, because a group that does not
reach `integer?/1`, `total?/1` or `replace/3` has no translation of
them.
-/

namespace Semantics

-- Simp lists name what some cases of a split need and others do not.
set_option linter.unusedSimpArgs false

open Lynx
open Elixir.Burnish.Core

theorem andAlso_true {a b : Except Exception Term} {bb : Bool}
    (h : Lynx.Except.andAlso a b bb = .ok Term.true) : a = .ok Term.true ∧ b = .ok Term.true := by
  rw [Lynx.Except.andAlso_eq] at h
  cases a with
  | error e => simp at h
  | ok v =>
    simp only [bind, Except.bind] at h
    split at h
    · exact ⟨rfl, h⟩
    · simp_all [Term.true]
    · simp_all [Term.true]

theorem int_of (t : Term) (h : Erlang.erlang.«is_integer/1» t = .ok Term.true) :
    ∃ i, t = .integer i := by
  cases t <;> simp_all [Erlang.erlang.«is_integer/1», Term.true, Term.false]

theorem bool_of (t : Term) (h : Erlang.erlang.«is_boolean/1» t = .ok Term.true) :
    t = .atom "true" ∨ t = .atom "false" := by
  unfold Erlang.erlang.«is_boolean/1» at h
  split at h <;> simp_all [Term.true, Term.false]

/-! Truthiness, as `if`, `!`, `&&` and `||` decide it. -/

/-- Elixir's truthiness: everything but `false` and `nil`. -/
def truthy (v : Term) : Bool :=
  match v.isMember [Term.atom "false", Term.atom "nil"] with
  | .atom "true" => false
  | _ => true

theorem truthy_of_not_member {v : Term}
    (h : v.isMember [Term.atom "false", Term.atom "nil"] = Term.atom "true" → False) :
    truthy v = true := by
  unfold truthy
  split
  · next h' => exact absurd h' h
  · rfl

theorem falsy_of_member {v : Term}
    (h : v.isMember [Term.atom "false", Term.atom "nil"] = Term.atom "true") :
    truthy v = false := by
  simp [truthy, h]

@[simp] theorem truthy_true : truthy (.atom "true") = true := by
  simp [truthy, Term.isMember]

@[simp] theorem truthy_false : truthy (.atom "false") = false := by
  simp [truthy, Term.isMember]

/-! Results, and going on from one. -/

/-- What an evaluation that returned `v` gives, with the state `s` after it. -/
abbrev R (v s : Term) : Term := .tuple #[.tuple #[.atom "ok", v], s]

/-- Go on from an evaluation that returned; pass anything else on. -/
def andThen (r : Except Exception Term) (k : Term → Term → Except Exception Term) :
    Except Exception Term :=
  r >>= fun t => match t with
    | .tuple ⟨[.tuple ⟨[.atom "ok", x]⟩, s]⟩ => k x s
    | other => pure other

@[simp] theorem andThen_R (v s : Term) (k : Term → Term → Except Exception Term) :
    andThen (.ok (R v s)) k = k v s := rfl

@[simp] theorem andThen_error (e : Exception) (k : Term → Term → Except Exception Term) :
    andThen (.error e) k = .error e := rfl

/-- An operand that did not return passes through. -/
theorem andThen_pass {r : Except Exception Term} (h : ∀ v s, r ≠ .ok (R v s))
    (k : Term → Term → Except Exception Term) : andThen r k = r := by
  cases r with
  | error e => rfl
  | ok t =>
    simp only [andThen, bind, Except.bind]
    split
    · next x s => exact absurd rfl (h x s)
    · rfl

/-- An operand either returned or passes through. -/
theorem returned_or_not (r : Except Exception Term) :
    (∃ v s, r = .ok (R v s)) ∨ ∀ v s, r ≠ .ok (R v s) := by
  by_cases h : ∃ v s, r = .ok (R v s)
  · exact .inl h
  · exact .inr fun v s e => h ⟨v, s, e⟩

/-- Continuations that agree wherever the operand returns give one result. -/
theorem andThen_congr {r : Except Exception Term} {k1 k2 : Term → Term → Except Exception Term}
    (h : ∀ v s, r = .ok (R v s) → k1 v s = k2 v s) : andThen r k1 = andThen r k2 := by
  rcases returned_or_not r with ⟨v, s, rfl⟩ | n
  · simpa using h v s rfl
  · rw [andThen_pass n, andThen_pass n]

/-- A continuation that gives back what it was given changes nothing. -/
theorem andThen_self {r : Except Exception Term} {k : Term → Term → Except Exception Term}
    (h : ∀ v s, r = .ok (R v s) → k v s = .ok (R v s)) : andThen r k = r := by
  rcases returned_or_not r with ⟨v, s, rfl⟩ | n
  · simpa using h v s rfl
  · exact andThen_pass n k

theorem andThen_assoc (r : Except Exception Term) (k1 k2 : Term → Term → Except Exception Term) :
    andThen (andThen r k1) k2 = andThen r (fun v s => andThen (k1 v s) k2) := by
  rcases returned_or_not r with ⟨v, s, rfl⟩ | n
  · simp
  · rw [andThen_pass n, andThen_pass n, andThen_pass n]

/-- An `andThen` that returned went through its operand's return. -/
theorem andThen_ok_R {r : Except Exception Term} {k : Term → Term → Except Exception Term}
    {v s : Term} (h : andThen r k = .ok (R v s)) :
    ∃ x s1, r = .ok (R x s1) ∧ k x s1 = .ok (R v s) := by
  rcases returned_or_not r with ⟨x, s1, rfl⟩ | n
  · exact ⟨x, s1, rfl, by simpa using h⟩
  · rw [andThen_pass n] at h
    exact absurd h (n v s)

/-! Each form, stated with `andThen`. -/

@[simp] theorem eval_lit (v env s : Term) :
    «eval/3» (.tuple ⟨[.atom "lit", v]⟩) env s = .ok (R v s) := by
  simp [«eval/3», pure, Except.pure]

theorem eval_var (n env s : Term) :
    «eval/3» (.tuple ⟨[.atom "var", n]⟩) env s =
      (Elixir.Map.«get/2» env n >>= fun v => pure (R v s)) := by
  simp [«eval/3»]

theorem eval_call (c env s : Term) :
    «eval/3» (.tuple ⟨[.atom "call", c]⟩) env s = «call/3» c env s := by
  simp [«eval/3»]

theorem eval_op (o a b env s : Term) :
    «eval/3» (.tuple ⟨[.atom "op", o, a, b]⟩) env s =
      andThen («eval/3» a env s) fun x s1 =>
        andThen («eval/3» b env s1) fun y s2 =>
          «attempt/3» o x y >>= fun r => pure (.tuple #[r, s2]) := by
  simp only [«eval/3», andThen]
  rfl

/-- The fall-through `if`, `!`, `&&` and `||` translate to, on `x`. -/
local macro "truthy_split" : tactic => `(tactic| (
  try dsimp only
  simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
  split
  · next h => simp [falsy_of_member h, bind, Except.bind, pure, Except.pure]
  · next h => simp [truthy_of_not_member h, bind, Except.bind, pure, Except.pure]))

/-- `!` evaluates its operand and negates its truthiness; it never raises. -/
theorem eval_not (a env s : Term) :
    «eval/3» (.tuple ⟨[.atom "not", a]⟩) env s =
      andThen («eval/3» a env s) fun x s1 =>
        .ok (R (if truthy x then .atom "false" else .atom "true") s1) := by
  simp only [«eval/3», andThen]
  congr 1
  funext t
  split
  · truthy_split
  · split <;> simp_all

/-- `&&` evaluates its second operand only when the first is truthy. -/
theorem eval_and (a b env s : Term) :
    «eval/3» (.tuple ⟨[.atom "and", a, b]⟩) env s =
      andThen («eval/3» a env s) fun x s1 =>
        if truthy x then «eval/3» b env s1 else .ok (R x s1) := by
  simp only [«eval/3», andThen]
  congr 1
  funext t
  split
  · truthy_split
  · split <;> simp_all

/-- `||` evaluates its second operand only when the first is falsy. -/
theorem eval_or (a b env s : Term) :
    «eval/3» (.tuple ⟨[.atom "or", a, b]⟩) env s =
      andThen («eval/3» a env s) fun x s1 =>
        if truthy x then .ok (R x s1) else «eval/3» b env s1 := by
  simp only [«eval/3», andThen]
  congr 1
  funext t
  split
  · truthy_split
  · split <;> simp_all

/-- An `if` evaluates its condition, then the branch its truthiness picks. -/
theorem eval_if (c t e env s : Term) :
    «eval/3» (.tuple ⟨[.atom "if", c, t, e]⟩) env s =
      andThen («eval/3» c env s) fun x s1 =>
        if truthy x then «eval/3» t env s1 else «eval/3» e env s1 := by
  simp only [«eval/3», andThen]
  congr 1
  funext r
  split
  · truthy_split
  · split <;> simp_all

/-- A `case` evaluates its subject, then its clauses with the subject
bound under `0`. -/
theorem eval_case (sub cl env s : Term) :
    «eval/3» (.tuple ⟨[.atom "case", sub, cl]⟩) env s =
      andThen («eval/3» sub env s) fun v s1 =>
        Erlang.maps.«put/3» (.integer 0) v env >>= fun env' => «eval/3» cl env' s1 := by
  simp only [«eval/3», andThen]
  rfl

/-- A clause matches the subject against its pattern, and runs its body
with what the pattern bound, or the clauses after it with nothing bound. -/
theorem eval_match (p t e env s : Term) :
    «eval/3» (.tuple ⟨[.atom "match", p, t, e]⟩) env s =
      (Elixir.Map.«get/2» env (.integer 0) >>= fun v =>
        «match/3» p v env >>= fun r => match r with
          | .tuple ⟨[.atom "ok", b]⟩ => «eval/3» t b s
          | .atom "error" => «eval/3» e env s
          | other => .error (.error (.tuple #[.atom "case_clause", other]))) := by
  simp only [«eval/3»]
  rfl

theorem eval_subject (env s : Term) :
    «eval/3» (.tuple ⟨[.atom "subject"]⟩) env s =
      (Elixir.Map.«get/2» env (.integer 0) >>= fun v => pure (R v s)) := by
  simp [«eval/3»]

theorem eval_fail (env s : Term) :
    «eval/3» (.tuple ⟨[.atom "fail"]⟩) env s =
      (Elixir.Map.«get/2» env (.integer 0) >>= fun v =>
        pure (.tuple #[.tuple #[.atom "raise", .atom "error",
          .tuple #[.atom "case_clause", v]], s])) := by
  simp [«eval/3»]

theorem eval_cons (h t env s : Term) :
    «eval/3» (.tuple ⟨[.atom "cons", h, t]⟩) env s =
      andThen («eval/3» h env s) fun x s1 =>
        andThen («eval/3» t env s1) fun y s2 => .ok (R (.cons x y) s2) := by
  simp only [«eval/3», andThen]
  rfl

theorem eval_tuple (l env s : Term) :
    «eval/3» (.tuple ⟨[.atom "tuple", l]⟩) env s =
      andThen («eval/3» l env s) fun xs s1 =>
        «tupled/1» xs >>= fun r => pure (.tuple #[r, s1]) := by
  simp only [«eval/3», andThen]
  rfl

/-! What the operators give. -/

theorem apply_eq (x y : Term) :
    «apply_op/3» (.atom "eq") x y =
      .ok (if Term.equal (Term.fuel x y) x y then Term.true else Term.false) := by
  simp [«apply_op/3», Erlang.erlang.«==/2»]

theorem apply_ne (x y : Term) :
    «apply_op/3» (.atom "ne") x y =
      .ok (if Term.equal (Term.fuel x y) x y then Term.false else Term.true) := by
  simp [«apply_op/3», Erlang.erlang.«/=/2»]

theorem apply_lt (x y : Term) :
    «apply_op/3» (.atom "lt") x y =
      .ok (if (Term.compare (Term.fuel x y) x y).isLT then Term.true else Term.false) := by
  simp [«apply_op/3», Erlang.erlang.«</2»]

theorem apply_gt (x y : Term) :
    «apply_op/3» (.atom "gt") x y =
      .ok (if (Term.compare (Term.fuel x y) x y).isGT then Term.true else Term.false) := by
  simp [«apply_op/3», Erlang.erlang.«>/2»]

theorem apply_le (x y : Term) :
    «apply_op/3» (.atom "le") x y =
      .ok (if (Term.compare (Term.fuel x y) x y).isLE then Term.true else Term.false) := by
  simp [«apply_op/3», Erlang.erlang.«=</2»]

theorem apply_ge (x y : Term) :
    «apply_op/3» (.atom "ge") x y =
      .ok (if (Term.compare (Term.fuel x y) x y).isGE then Term.true else Term.false) := by
  simp [«apply_op/3», Erlang.erlang.«>=/2»]

theorem attempt_of_ok {o x y v : Term} (h : «apply_op/3» o x y = .ok v) :
    «attempt/3» o x y = .ok (.tuple #[.atom "ok", v]) := by
  simp [«attempt/3», h, bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]

/-- An operator applied to two operands that returned, with the state after them. -/
theorem op_result {o x y s v : Term} (h : «apply_op/3» o x y = .ok v) :
    («attempt/3» o x y >>= fun r => pure (.tuple #[r, s])) = .ok (R v s) := by
  simp [attempt_of_ok h, bind, Except.bind, pure, Except.pure]

/-! Evaluation never exhausts: every operator and library call it makes
returns or raises an exception, which `attempt` catches. The laws need
this because they catch what a term that is no expression raises, and
`try` lets `exhausted` through. -/

/-- A computation that does not exhaust. -/
abbrev NX (r : Except Exception Term) : Prop := r ≠ .error .exhausted

theorem bind_nx {a : Except Exception Term} {f : Term → Except Exception Term}
    (ha : NX a) (hf : ∀ v, NX (f v)) : NX (a >>= f) := by
  cases a <;> simp_all [NX, bind, Except.bind]

theorem elim_nx (o : Option Term.FiniteFloat) :
    NX (o.elim (throw (.error (.atom "badarith"))) fun value => .ok (.float value)) := by
  cases o <;> simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem add_nx (x y : Term) : NX (Erlang.erlang.«+/2» x y) := by
  unfold Erlang.erlang.«+/2»
  split <;> first | exact elim_nx _ | simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem sub_nx (x y : Term) : NX (Erlang.erlang.«-/2» x y) := by
  unfold Erlang.erlang.«-/2»
  split <;> first | exact elim_nx _ | simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem mul_nx (x y : Term) : NX (Erlang.erlang.«*/2» x y) := by
  unfold Erlang.erlang.«*/2»
  split <;> first | exact elim_nx _ | simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem apply_op_nx (op x y : Term) : NX («apply_op/3» op x y) := by
  unfold «apply_op/3»
  split
  · exact add_nx x y
  · exact sub_nx x y
  · exact mul_nx x y
  · simp [NX, Erlang.erlang.«==/2»]
  · simp [NX, Erlang.erlang.«/=/2»]
  · simp [NX, Erlang.erlang.«</2»]
  · simp [NX, Erlang.erlang.«>/2»]
  · simp [NX, Erlang.erlang.«=</2»]
  · simp [NX, Erlang.erlang.«>=/2»]
  · simp [NX]

theorem map_get_nx (m k : Term) : NX (Elixir.Map.«get/2» m k) := by
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp [NX, Erlang.erlang.«error/2»]

theorem andThen_nx {r : Except Exception Term} {k : Term → Term → Except Exception Term}
    (hr : NX r) (hk : ∀ v s, NX (k v s)) : NX (andThen r k) := by
  rcases returned_or_not r with ⟨v, s, rfl⟩ | n
  · simpa using hk v s
  · rwa [andThen_pass n]

theorem attempt_nx (o x y : Term) : NX («attempt/3» o x y) := by
  cases h : «apply_op/3» o x y with
  | ok v => simp [attempt_of_ok h, NX]
  | error e =>
    have ne : e ≠ .exhausted := fun he => apply_op_nx o x y (by rw [h, he])
    simp [«attempt/3», h, NX, bind, Except.bind, Lynx.Except.tryWith_error _ _ _ ne]

theorem map_get3_nx (m k d : Term) : NX (Elixir.Map.«get/3» m k d) := by
  unfold Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp [NX, Erlang.erlang.«error/2»]

/-! A world answers a call `returns_boolean?/1` names with a boolean,
or by raising. -/

/-- A computation that returns a boolean. -/
abbrev IsBool (r : Except Exception Term) : Prop := r = .ok Term.true ∨ r = .ok Term.false

theorem andAlso_bool {a b : Except Exception Term} {bb : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.andAlso a b bb) := by
  rcases ha with rfl | rfl
  · simpa [Lynx.Except.andAlso_eq, bind, Except.bind, Term.true] using hb
  · simp [IsBool, Lynx.Except.andAlso_eq, Term.true, Term.false]

theorem is_boolean_bool (x : Term) : IsBool (Erlang.erlang.«is_boolean/1» x) := by
  unfold Erlang.erlang.«is_boolean/1»
  split <;> simp [IsBool]

theorem arity_returns (l : Term) : ∃ i : Int, «arity/1» l = .ok (.integer i) := by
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

theorem member_bool (v : Term) (l : List Term) :
    IsBool (Erlang.lists.«member/2» v (Term.list l)) := by
  rw [Erlang.lists.«member/2_list»]
  split <;> simp [IsBool, Term.true, Term.false]

theorem literal_pattern_bool (args : Term) : IsBool («literal_pattern?/1» args) := by
  unfold «literal_pattern?/1»
  split
  · unfold «literal_binary?/1»
    split <;> (unfold Erlang.erlang.«is_binary/1»; split <;> simp [IsBool, Term.true, Term.false])
  · simp [IsBool, pure, Except.pure, Term.false]

theorem returns_bool (c : Term) : IsBool («returns_boolean?/1» c) := by
  unfold «returns_boolean?/1»
  split
  · rename_i args
    obtain ⟨i, hi⟩ := arity_returns args
    simp only [hi, bind, Except.bind]
    rcases member_bool (Term.tuple #[_, _, .integer i]) [_, _, _] with h | h <;> rw [h]
    · exact literal_pattern_bool _
    · exact member_bool _ _
  · rename_i args _
    obtain ⟨i, hi⟩ := arity_returns args
    simp only [hi, bind, Except.bind]
    exact member_bool _ _
  · simp [IsBool, pure, Except.pure, Term.false]

theorem typed_nx (c r : Term) : NX («typed/2» c r) := by
  unfold «typed/2»
  split
  · rename_i v
    rcases returns_bool c with h | h <;> rcases is_boolean_bool v with hb | hb <;>
      simp [h, hb, Lynx.Except.andAlso_eq, Erlang.erlang.«not/1», NX, bind, Except.bind, pure,
        Except.pure, Term.true, Term.false]
  · simp [NX, pure, Except.pure]

/-- What `typed/2` gives for a call that returns a boolean, if it
returned: a boolean. -/
theorem typed_bool (c r v : Term) (h : «returns_boolean?/1» c = .ok Term.true)
    (ht : «typed/2» c r = .ok (.tuple #[.atom "ok", v])) :
    v = .atom "true" ∨ v = .atom "false" := by
  unfold «typed/2» at ht
  split at ht
  · rename_i w
    rcases is_boolean_bool w with hb | hb
    · simp [h, hb, Lynx.Except.andAlso_eq, Erlang.erlang.«not/1», bind, Except.bind, pure,
        Except.pure, Term.true, Term.false] at ht
      subst ht
      exact bool_of _ hb
    · simp [h, hb, Lynx.Except.andAlso_eq, Erlang.erlang.«not/1», bind, Except.bind, pure,
        Except.pure, Term.true, Term.false] at ht
  · rename_i nm
    simp [pure, Except.pure] at ht
    exact (nm _ ht).elim

theorem put_nx (k v m : Term) : NX (Erlang.maps.«put/3» k v m) := by
  unfold Erlang.maps.«put/3»
  split <;> simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem find_nx (k m : Term) : NX (Erlang.maps.«find/2» k m) := by
  unfold Erlang.maps.«find/2»
  split <;> (try split) <;> simp [NX, throw, throwThe, MonadExceptOf.throw]

theorem is_atom_nx (x : Term) : NX (Erlang.erlang.«is_atom/1» x) := by
  unfold Erlang.erlang.«is_atom/1»; split <;> simp [NX]

theorem is_list_nx (x : Term) : NX (Erlang.erlang.«is_list/1» x) := by
  unfold Erlang.erlang.«is_list/1»; split <;> simp [NX]

theorem orElse_nx {a b : Except Exception Term} {bb : Bool} (ha : NX a) (hb : NX b) :
    NX (Lynx.Except.orElse a b bb) := by
  rw [Lynx.Except.orElse_eq]
  cases a with
  | error e => simpa [bind, Except.bind] using ha
  | ok v =>
    simp only [bind, Except.bind]
    split <;> simp_all [NX]

theorem names_in_nx (c acc : Term) : NX («names_in/2» c acc) := by
  induction c, acc using «names_in/2».induct with
  | case1 acc form mt args ih1 ih2 =>
    rw [«names_in/2».eq_def]
    try dsimp only
    exact bind_nx (is_atom_nx _) fun _ => bind_nx (is_atom_nx _) fun _ => by
      split
      · simp [NX, pure, Except.pure]
      · exact bind_nx ih1 fun x => ih2 x
  | case2 acc a b ih1 ih2 =>
    rw [«names_in/2».eq_def]
    exact bind_nx ih1 fun x => ih2 x
  | case3 acc h t ih1 ih2 =>
    rw [«names_in/2».eq_def]
    exact bind_nx ih1 fun x => ih2 x
  | case4 acc leaf n1 n2 n3 =>
    rw [«names_in/2».eq_def]
    split
    · exact (n1 _ _ _ rfl).elim
    · exact (n2 _ _ rfl).elim
    · exact (n3 _ _ rfl).elim
    · simp [NX, pure, Except.pure]

theorem reads_binding_nx (c : Term) : NX («reads_binding?/1» c) := by
  induction c using «reads_binding?/1».induct with
  | case1 form mt args ih1 ih2 =>
    rw [«reads_binding?/1».eq_def]
    try dsimp only
    exact bind_nx (is_list_nx _) fun _ => by
      split
      · simp [NX, pure, Except.pure]
      · exact orElse_nx ih1 ih2
  | case2 a b ih1 ih2 =>
    rw [«reads_binding?/1».eq_def]
    exact orElse_nx ih1 ih2
  | case3 h t ih1 ih2 =>
    rw [«reads_binding?/1».eq_def]
    exact orElse_nx ih1 ih2
  | case4 leaf n1 n2 n3 =>
    rw [«reads_binding?/1».eq_def]
    split
    · exact (n1 _ _ _ rfl).elim
    · exact (n2 _ _ rfl).elim
    · exact (n3 _ _ rfl).elim
    · simp [NX, pure, Except.pure]

theorem taken_nx (ns env acc : Term) : NX («taken/3» ns env acc) := by
  induction ns, acc using «taken/3».induct with
  | case1 acc name rest ih1 ih2 =>
    rw [«taken/3».eq_def]
    try dsimp only
    exact bind_nx (find_nx _ _) fun _ => by
      split
      · exact bind_nx (put_nx _ _ _) fun x => ih1 x
      · exact ih2
      · simp [NX]
  | case2 acc names n1 =>
    rw [«taken/3».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · simp [NX, pure, Except.pure]

theorem visible_nx (c env : Term) : NX («visible/2» c env) := by
  unfold «visible/2»
  exact bind_nx (reads_binding_nx c) fun v => by
    split
    · simp [NX, pure, Except.pure]
    · exact bind_nx (names_in_nx _ _) fun _ => taken_nx _ _ _
    · simp [NX]

theorem match_nx (p v env : Term) : NX («match/3» p v env) := by
  induction p, v, env using «match/3».induct with
  | case1 env name value =>
    rw [«match/3».eq_def]
    exact bind_nx (put_nx _ _ _) fun _ => by simp [NX, pure, Except.pure]
  | case2 env value =>
    rw [«match/3».eq_def]
    simp [NX, pure, Except.pure]
  | case3 env lit value =>
    rw [«match/3».eq_def]
    exact bind_nx (by simp [NX, Erlang.erlang.«=:=/2»]) fun _ => by
      split <;> simp [NX, pure, Except.pure]
  | case4 env ph pt h t ih1 ih2 =>
    rw [«match/3».eq_def]
    try dsimp only
    exact bind_nx ih1 fun _ => by
      split
      · exact ih2 _
      · simp [NX, pure, Except.pure]
      · simp [NX]
  | case5 env plist value ih =>
    rw [«match/3».eq_def]
    try dsimp only
    exact bind_nx (by unfold Erlang.erlang.«is_tuple/1»; split <;> simp [NX]) fun _ => by
      split
      · exact bind_nx (by unfold Erlang.erlang.«tuple_to_list/1»; split <;> simp [NX]) fun x => ih x
      · simp [NX, pure, Except.pure]
      · simp [NX]
  | case6 env pat value n1 n2 n3 n4 n5 =>
    rw [«match/3».eq_def]
    split
    · exact (n1 _ rfl).elim
    · exact (n2 rfl).elim
    · exact (n3 _ rfl).elim
    · exact (n4 _ _ _ _ rfl rfl).elim
    · exact (n5 _ rfl).elim
    · simp [NX, pure, Except.pure]

theorem proper_nx (xs : Term) : NX («proper?/1» xs) := by
  induction xs using «proper?/1».induct with
  | case1 x rest ih =>
    rw [«proper?/1».eq_def]; exact ih
  | case2 =>
    rw [«proper?/1».eq_def]; simp [NX, pure, Except.pure]
  | case3 other n1 n2 =>
    rw [«proper?/1».eq_def]
    split
    · exact (n1 _ _ rfl).elim
    · exact (n2 rfl).elim
    · simp [NX, pure, Except.pure]

theorem ite_nx (c : Prop) [Decidable c] (x e : Term) :
    NX (if c then .ok x else .error (.error e)) := by
  by_cases h : c <;> simp [h, NX]

theorem list_to_tuple_nx (xs : Term) : NX (Erlang.erlang.«list_to_tuple/1» xs) := by
  unfold Erlang.erlang.«list_to_tuple/1»
  split
  · exact ite_nx _ _ _
  · simp [NX]

theorem tupled_nx (xs : Term) : NX («tupled/1» xs) := by
  unfold «tupled/1»
  exact bind_nx (proper_nx xs) fun _ => by
    split
    · exact bind_nx (list_to_tuple_nx _) fun _ => by simp [NX, pure, Except.pure]
    · simp [NX, pure, Except.pure]
    · simp [NX]

theorem call_nx (c env s : Term) : NX («call/3» c env s) := by
  unfold «call/3»
  split
  · apply bind_nx (by unfold Erlang.erlang.«is_map/1»; split <;> simp [NX])
    intro v
    split <;> first
      | exact bind_nx (visible_nx _ _) fun _ => bind_nx (by simp [NX, pure, Except.pure]) fun _ =>
          bind_nx (map_get3_nx _ _ _) fun _ =>
            bind_nx (typed_nx _ _) fun _ => by simp [NX, pure, Except.pure]
      | simp [NX, pure, Except.pure]
  · simp [NX, pure, Except.pure]

/-- What a call that returns a boolean gives, if it returned: a boolean. -/
theorem call_bool (c env s v s' : Term) (h : «returns_boolean?/1» c = .ok Term.true)
    (hv : «call/3» c env s = .ok (R v s')) : v = .atom "true" ∨ v = .atom "false" := by
  unfold «call/3» at hv
  split at hv
  · rename_i answers log
    cases hm : Erlang.erlang.«is_map/1» answers with
    | error e => simp [hm, bind, Except.bind] at hv
    | ok b =>
      simp only [hm, bind, Except.bind] at hv
      split at hv
      · cases hw : «visible/2» c env with
        | error e => simp [hw] at hv
        | ok w =>
          simp only [hw, pure, Except.pure] at hv
          cases hg : Elixir.Map.«get/3» answers (.tuple #[c, w, log])
              (.tuple #[.atom "raise", .atom "error", .atom "no_result"]) with
          | error e => simp [hg] at hv
          | ok a =>
            cases ht : «typed/2» c a with
            | error e => simp [hg, ht] at hv
            | ok r =>
              simp [hg, ht, pure, Except.pure] at hv
              exact typed_bool c a v h (by rw [ht, hv.1])
      · simp [pure, Except.pure] at hv
      · simp at hv
  · simp [pure, Except.pure] at hv

theorem eval_nx (env x s : Term) : NX («eval/3» x env s) := by
  induction x, env, s using «eval/3».induct with
  | case1 env s v => simp [NX]
  | case2 env s n =>
    rw [eval_var]
    exact bind_nx (map_get_nx _ _) fun _ => by simp [NX, pure, Except.pure]
  | case3 env s c =>
    rw [eval_call]
    exact call_nx _ _ _
  | case4 env s o a b iha ihb =>
    rw [eval_op]
    exact andThen_nx iha fun _ s1 => andThen_nx (ihb s1) fun _ _ =>
      bind_nx (attempt_nx _ _ _) fun _ => by simp [NX, pure, Except.pure]
  | case5 env s a iha =>
    rw [eval_not]
    exact andThen_nx iha fun _ _ => by simp [NX]
  | case6 env s a b iha ihb =>
    rw [eval_and]
    exact andThen_nx iha fun _ s1 => by split <;> first | exact ihb s1 | simp [NX]
  | case7 env s a b iha ihb =>
    rw [eval_or]
    exact andThen_nx iha fun _ s1 => by split <;> first | exact ihb s1 | simp [NX]
  | case8 env s c t e ihc ihe iht =>
    rw [eval_if]
    exact andThen_nx ihc fun _ s1 => by split <;> first | exact iht s1 | exact ihe s1
  | case9 env s sub cl ihs ihc =>
    rw [eval_case]
    exact andThen_nx ihs fun _ s1 => bind_nx (put_nx _ _ _) fun env' => ihc s1 env'
  | case10 env s p t e iht ihe =>
    rw [eval_match]
    exact bind_nx (map_get_nx _ _) fun _ => bind_nx (match_nx _ _ _) fun _ => by
      split
      · exact iht _
      · exact ihe
      · simp [NX]
  | case11 env s =>
    rw [eval_subject]
    exact bind_nx (map_get_nx _ _) fun _ => by simp [NX, pure, Except.pure]
  | case12 env s =>
    rw [eval_fail]
    exact bind_nx (map_get_nx _ _) fun _ => by simp [NX, pure, Except.pure]
  | case13 env s h t ihh iht =>
    rw [eval_cons]
    exact andThen_nx ihh fun _ s1 => andThen_nx (iht s1) fun _ _ => by simp [NX]
  | case14 env s l ihl =>
    rw [eval_tuple]
    exact andThen_nx ihl fun _ _ => bind_nx (tupled_nx _) fun _ => by
      simp [NX, pure, Except.pure]
  | case15 env s x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 =>
    rw [«eval/3».eq_def]
    split <;> first
      | exact (n1 _ rfl).elim | exact (n2 _ rfl).elim | exact (n3 _ rfl).elim
      | exact (n4 _ _ _ rfl).elim | exact (n5 _ rfl).elim | exact (n6 _ _ rfl).elim
      | exact (n7 _ _ rfl).elim | exact (n8 _ _ _ rfl).elim | exact (n9 _ _ rfl).elim
      | exact (n10 _ _ _ rfl).elim | exact (n11 rfl).elim | exact (n12 rfl).elim
      | exact (n13 _ _ rfl).elim | exact (n14 _ rfl).elim | simp [NX]

/-- A computation that returns a value. -/
abbrev Ret (r : Except Exception Term) : Prop := ∃ v, r = .ok v

/-! What the laws observe. -/

theorem outcome_of_ok {x env s t : Term} (h : «eval/3» x env s = .ok t) :
    Elixir.Burnish.Test.Outcome.«outcome/3» x env s = .ok t := by
  simp [Elixir.Burnish.Test.Outcome.«outcome/3», h, Lynx.Except.tryWith_ok]

/-- An expression's outcome is always a value: what `eval` raises on a
term that is no expression is caught. -/
theorem outcome_ret (x env s : Term) : Ret (Elixir.Burnish.Test.Outcome.«outcome/3» x env s) := by
  cases he : «eval/3» x env s with
  | ok t => exact ⟨t, outcome_of_ok he⟩
  | error ex =>
    have nx : ex ≠ .exhausted := fun h => eval_nx env x s (by rw [he, h])
    exact ⟨.tuple #[.atom "not_an_expression", ex.classTerm, ex.reason],
      by simp [Elixir.Burnish.Test.Outcome.«outcome/3», he, Lynx.Except.tryWith_error _ _ _ nx]⟩

/-- An outcome shaped like a result is what `eval` gave: what it raises
on a term that is no expression is caught as a triple. -/
theorem eval_of_outcome {x env s v s' : Term}
    (h : Elixir.Burnish.Test.Outcome.«outcome/3» x env s = .ok (R v s')) :
    «eval/3» x env s = .ok (R v s') := by
  cases he : «eval/3» x env s with
  | ok t => rw [outcome_of_ok he] at h; exact h ▸ rfl
  | error ex =>
    have nx : ex ≠ .exhausted := fun h => eval_nx env x s (by rw [he, h])
    simp [Elixir.Burnish.Test.Outcome.«outcome/3», he, Lynx.Except.tryWith_error _ _ _ nx] at h

/-- Expressions that evaluate alike have one outcome. -/
theorem outcome_congr {x y env s : Term} (h : «eval/3» x env s = «eval/3» y env s) :
    Elixir.Burnish.Test.Outcome.«outcome/3» x env s =
      Elixir.Burnish.Test.Outcome.«outcome/3» y env s := by
  simp [Elixir.Burnish.Test.Outcome.«outcome/3», h]

end Semantics
