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
    «eval/3» (.tuple ⟨[.atom "call", c]⟩) env s = «call/2» c s := by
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

theorem call_nx (c s : Term) : NX («call/2» c s) := by
  unfold «call/2»
  split
  · apply bind_nx (by unfold Erlang.erlang.«is_map/1»; split <;> simp [NX])
    intro v
    split <;> first
      | exact bind_nx (map_get3_nx _ _ _) fun _ =>
          bind_nx (typed_nx _ _) fun _ => by simp [NX, pure, Except.pure]
      | simp [NX, pure, Except.pure]
  · simp [NX, pure, Except.pure]

/-- What a call that returns a boolean gives, if it returned: a boolean. -/
theorem call_bool (c s v s' : Term) (h : «returns_boolean?/1» c = .ok Term.true)
    (hv : «call/2» c s = .ok (R v s')) : v = .atom "true" ∨ v = .atom "false" := by
  unfold «call/2» at hv
  split at hv
  · rename_i answers log
    cases hm : Erlang.erlang.«is_map/1» answers with
    | error e => simp [hm, bind, Except.bind] at hv
    | ok b =>
      simp only [hm, bind, Except.bind] at hv
      split at hv
      · cases hg : Elixir.Map.«get/3» answers (.tuple #[c, log])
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
  induction x, s using «eval/3».induct with
  | case1 s v => simp [NX]
  | case2 s n =>
    rw [eval_var]
    exact bind_nx (map_get_nx _ _) fun _ => by simp [NX, pure, Except.pure]
  | case3 s c =>
    rw [eval_call]
    exact call_nx _ _
  | case4 s o a b iha ihb =>
    rw [eval_op]
    exact andThen_nx iha fun _ s1 => andThen_nx (ihb s1) fun _ _ =>
      bind_nx (attempt_nx _ _ _) fun _ => by simp [NX, pure, Except.pure]
  | case5 s a iha =>
    rw [eval_not]
    exact andThen_nx iha fun _ _ => by simp [NX]
  | case6 s a b iha ihb =>
    rw [eval_and]
    exact andThen_nx iha fun _ s1 => by split <;> first | exact ihb s1 | simp [NX]
  | case7 s a b iha ihb =>
    rw [eval_or]
    exact andThen_nx iha fun _ s1 => by split <;> first | exact ihb s1 | simp [NX]
  | case8 s c t e ihc ihe iht =>
    rw [eval_if]
    exact andThen_nx ihc fun _ s1 => by split <;> first | exact iht s1 | exact ihe s1
  | case9 s x n1 n2 n3 n4 n5 n6 n7 n8 =>
    unfold «eval/3»
    split <;> simp_all [NX]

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
