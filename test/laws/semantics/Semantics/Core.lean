module

public import Elixir.Burnish.Core
public import Elixir.Burnish.Test.Outcome

@[expose] public section

/-!
What `Burnish.Core` means, as Lynx translates it.

`eval/3` threads a state through evaluation and gives back the pair of
a result and the state after it. Every compound form takes one shape:
evaluate an operand, go on with its value and the state after it if it
returned, and pass anything else (a raise) on untouched. `andThen` is
that shape, and the `eval_*` lemmas state each form with it, so no later
proof takes the translation apart again.

On them rest: evaluation never exhausts, `integer?` and `total?` are
sound, and a rewrite in context is sound when its two sides evaluate
alike (`replace_congr`). The laws of every group that reasons about
`Burnish.Core` build on these.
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

theorem attempt_of_ok {o x y v : Term} (h : «apply_op/3» o x y = .ok v) :
    «attempt/3» o x y = .ok (.tuple #[.atom "ok", v]) := by
  simp [«attempt/3», h, bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]

/-- An operator applied to two operands that returned, with the state after them. -/
theorem op_result {o x y s v : Term} (h : «apply_op/3» o x y = .ok v) :
    («attempt/3» o x y >>= fun r => pure (.tuple #[r, s])) = .ok (R v s) := by
  simp [attempt_of_ok h, bind, Except.bind, pure, Except.pure]

/-! Evaluation never exhausts: every operator and library call it makes
returns or raises an exception, and `attempt` catches the exception.
The laws catch what a term that is no expression raises, and `try` lets
`exhausted` through, so they need this. -/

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

theorem call_nx (c s : Term) : NX («call/2» c s) := by
  unfold «call/2»
  split <;> simp [NX, pure, Except.pure]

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

/-! The analyses are sound. -/

/-- What `integer?` claims: every value of the expression is an integer. -/
theorem integer_spec (x : Term) (h : «integer?/1» x = .ok Term.true) :
    ∀ env s v s', «eval/3» x env s = .ok (R v s') → ∃ n, v = .integer n := by
  induction x using «integer?/1».induct with
  | case1 value =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    simp only [eval_lit, Except.ok.injEq, Term.tuple.injEq] at hv
    simp at hv
    obtain ⟨rfl, -⟩ := hv
    exact int_of _ h
  | case2 a b iha ihb | case3 a b iha ihb | case4 a b iha ihb =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    rw [eval_op] at hv
    obtain ⟨x, s1, ea, hk⟩ := andThen_ok_R hv
    obtain ⟨y, s2, eb, hk⟩ := andThen_ok_R hk
    obtain ⟨m, rfl⟩ := iha ha env s x s1 ea
    obtain ⟨n, rfl⟩ := ihb hb env s1 y s2 eb
    simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure,
      Lynx.Except.tryWith_ok] at hk
    exact ⟨_, hk.1.symm⟩
  | case5 c t e iht ihe =>
    intro env s v s' hv
    simp only [«integer?/1»] at h
    obtain ⟨ht, he⟩ := andAlso_true h
    rw [eval_if] at hv
    obtain ⟨x, s1, -, hk⟩ := andThen_ok_R hv
    split at hk
    · exact iht ht env s1 v s' hk
    · exact ihe he env s1 v s' hk
  | case6 x n1 n2 n3 n4 n5 =>
    exfalso
    unfold «integer?/1» at h
    split at h <;> simp_all

/-- A computation that returns a value. -/
abbrev Ret (r : Except Exception Term) : Prop := ∃ v, r = .ok v

theorem map_get_ret (m k : Term) (hm : Erlang.erlang.«is_map/1» m = .ok Term.true) :
    ∃ v, Elixir.Map.«get/2» m k = .ok v := by
  cases m <;> simp [Erlang.erlang.«is_map/1», Term.true, Term.false] at hm
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp

set_option hygiene false in
/-- An arithmetic operator on two total integer operands returns `w m n`. -/
local macro "int_total" iha:ident ihb:ident w:term : tactic => `(tactic| (
  intro s
  simp only [«total?/1»] at h
  obtain ⟨h1, hib⟩ := andAlso_true h
  obtain ⟨h2, hia⟩ := andAlso_true h1
  obtain ⟨hta, htb⟩ := andAlso_true h2
  obtain ⟨va, ea⟩ := $iha hta s
  obtain ⟨vb, eb⟩ := $ihb htb s
  obtain ⟨m, rfl⟩ := integer_spec _ hia env s _ s ea
  obtain ⟨n, rfl⟩ := integer_spec _ hib env s _ s eb
  refine ⟨$w m n, ?_⟩
  rw [eval_op, ea, andThen_R, eb, andThen_R]
  simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]))

/-- What `total?` claims: in an environment that is a map, the expression
returns, making no calls, so the state is as it was. -/
theorem total_spec (x : Term) (h : «total?/1» x = .ok Term.true) (env : Term)
    (hm : Erlang.erlang.«is_map/1» env = .ok Term.true) :
    ∀ s, ∃ v, «eval/3» x env s = .ok (R v s) := by
  induction x using «total?/1».induct with
  | case1 value => exact fun s => ⟨value, by simp⟩
  | case2 name =>
    intro s
    obtain ⟨v, hv⟩ := map_get_ret env name hm
    exact ⟨v, by simp [eval_var, hv, bind, Except.bind, pure, Except.pure]⟩
  | case3 a b iha ihb =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨va, ea⟩ := iha ha s
    obtain ⟨vb, eb⟩ := ihb hb s
    exact ⟨_, by rw [eval_op, ea, andThen_R, eb, andThen_R, op_result (apply_eq va vb)]⟩
  | case4 a b iha ihb =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨va, ea⟩ := iha ha s
    obtain ⟨vb, eb⟩ := ihb hb s
    exact ⟨_, by rw [eval_op, ea, andThen_R, eb, andThen_R, op_result (apply_ne va vb)]⟩
  | case5 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m + n))
  | case6 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m - n))
  | case7 a b iha ihb => int_total iha ihb (fun m n => Term.integer (m * n))
  | case8 a ih =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨v, ev⟩ := ih h s
    exact ⟨_, by rw [eval_not, ev, andThen_R]⟩
  | case9 a b iha ihb =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨v, ev⟩ := iha ha s
    rw [eval_and, ev, andThen_R]
    split
    · exact ihb hb s
    · exact ⟨v, rfl⟩
  | case10 a b iha ihb =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    obtain ⟨v, ev⟩ := iha ha s
    rw [eval_or, ev, andThen_R]
    split
    · exact ⟨v, rfl⟩
    · exact ihb hb s
  | case11 c t e ihc iht ihe =>
    intro s
    simp only [«total?/1»] at h
    obtain ⟨h1, he⟩ := andAlso_true h
    obtain ⟨hc, ht⟩ := andAlso_true h1
    obtain ⟨v, ev⟩ := ihc hc s
    rw [eval_if, ev, andThen_R]
    split
    · exact iht ht s
    · exact ihe he s
  | case12 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 =>
    exfalso
    unfold «total?/1» at h
    split at h
    all_goals first
      | exact n1 _ rfl | exact n2 _ rfl | exact n3 _ _ rfl | exact n4 _ _ rfl
      | exact n5 _ _ rfl | exact n6 _ _ rfl | exact n7 _ _ rfl | exact n8 _ rfl
      | exact n9 _ _ rfl | exact n10 _ _ rfl | exact n11 _ _ _ rfl
      | simp [pure, Except.pure, Term.true] at h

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

/-- `x + 0 → x` keeps evaluation exactly, for `x` whose values are integers. -/
theorem eval_add_zero (e env s : Term) (hi : «integer?/1» e = .ok Term.true) :
    «eval/3» (.tuple #[.atom "op", .atom "add", e, .tuple #[.atom "lit", .integer 0]]) env s =
      «eval/3» e env s := by
  rw [eval_op]
  apply andThen_self
  intro v s1 he
  obtain ⟨n, rfl⟩ := integer_spec e hi env s _ _ he
  simp [«attempt/3», «apply_op/3», bind, Except.bind, pure, Except.pure, Lynx.Except.tryWith_ok]

/-- Expressions that evaluate alike have one outcome. -/
theorem outcome_congr {x y env s : Term} (h : «eval/3» x env s = «eval/3» y env s) :
    Elixir.Burnish.Test.Outcome.«outcome/3» x env s =
      Elixir.Burnish.Test.Outcome.«outcome/3» y env s := by
  simp [Elixir.Burnish.Test.Outcome.«outcome/3», h]

/-! Congruence. -/

theorem bind_pure_ok {r : Except Exception Term} {f : Term → Term} {t : Term}
    (h : (r >>= fun x => pure (f x)) = .ok t) : ∃ x, r = .ok x ∧ t = f x := by
  cases r with
  | error _ => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, by simpa [bind, Except.bind, pure, Except.pure] using h.symm⟩

/-- Rewriting a subexpression to one that evaluates alike, in every
environment and state, leaves the whole expression evaluating alike.
This is what lets a rule proved at the root apply anywhere. -/
theorem replace_congr (P : Term → Prop) (t p a b : Term)
    (same : ∀ env, P env → ∀ s, «eval/3» a env s = «eval/3» b env s) :
    ∀ ta tb, «replace/3» t p a = .ok ta → «replace/3» t p b = .ok tb →
      ∀ env, P env → ∀ s, «eval/3» ta env s = «eval/3» tb env s := by
  induction t, p using «replace/3».induct with
  | case1 x =>
    intro ta tb ha hb env hp
    simp only [«replace/3», pure, Except.pure, Except.ok.injEq] at ha hb
    subst ha hb
    exact same env hp
  | case2 _ _ _ _ ih | case3 _ _ _ _ ih | case4 _ _ ih | case5 _ _ _ ih | case6 _ _ _ ih
  | case7 _ _ _ ih | case8 _ _ _ ih | case9 _ _ _ _ ih | case10 _ _ _ _ ih
  | case11 _ _ _ _ ih =>
    intro ta tb ha hb env hp
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2 env hp
    intro s
    simp only [eval_op, eval_not, eval_and, eval_or, eval_if, e]
  | case12 t p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 =>
    intro ta tb ha
    exfalso
    unfold «replace/3» at ha
    split at ha
    all_goals first
      | exact n0 rfl | exact n1 _ _ _ _ rfl rfl | exact n2 _ _ _ _ rfl rfl
      | exact n3 _ _ rfl rfl | exact n4 _ _ _ rfl rfl | exact n5 _ _ _ rfl rfl
      | exact n6 _ _ _ rfl rfl | exact n7 _ _ _ rfl rfl | exact n8 _ _ _ _ rfl rfl
      | exact n9 _ _ _ _ rfl rfl | exact n10 _ _ _ _ rfl rfl
      | simp at ha

end Semantics
