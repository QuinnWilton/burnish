module

public import Elixir.Burnish.Core
public import Elixir.Burnish.CoreLawsTest

@[expose] public section

namespace CoreLaws

open Lynx
open Elixir.Burnish.Core
open Elixir.Burnish.CoreLawsTest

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

/-- Elixir's truthiness: everything but `false` and `nil`. -/
def truthy (v : Term) : Bool :=
  match v.isMember [Term.atom "false", Term.atom "nil"] with
  | .atom "true" => false
  | _ => true

/-- An `if` evaluates its condition, then the branch its truthiness picks. -/
theorem eval_if (c t e env : Term) :
    «eval/2» (.tuple ⟨[.atom "if", c, t, e]⟩) env =
      (do
        let cv ← «eval/2» c env
        if truthy cv then «eval/2» t env else «eval/2» e env) := by
  simp only [«eval/2»]
  cases «eval/2» c env with
  | error ex => rfl
  | ok cv =>
    simp only [bind, Except.bind, truthy, Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    split
    · next h => simp [h]
    · next h =>
      have picked : (match cv.isMember [Term.atom "false", Term.atom "nil"] with
          | Term.atom "true" => false
          | _ => true) = true := by
        split
        · next h' => exact absurd h' h
        · rfl
      simp only [picked, ↓reduceIte]

/-! Evaluation never exhausts: it is structurally recursive, and every
operator and library call it makes returns or raises an exception. The
laws catch exceptions, and `try` lets `exhausted` through, so they need
this. -/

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
  · simp [NX]

theorem map_get_nx (m k : Term) : NX (Elixir.Map.«get/2» m k) := by
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp [NX, Erlang.erlang.«error/2»]

theorem eval_nx (x env : Term) : NX («eval/2» x env) := by
  induction x using «eval/2».induct with
  | case1 value => simp [«eval/2», NX, pure, Except.pure]
  | case2 name =>
    simp only [«eval/2»]
    exact map_get_nx _ _
  | case3 op a b iha ihb =>
    simp only [«eval/2»]
    exact bind_nx iha fun _ => bind_nx ihb fun _ => apply_op_nx _ _ _
  | case4 a ih =>
    simp only [«eval/2»]
    refine bind_nx ih fun v => ?_
    simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    split <;> simp [NX]
  | case5 a b iha ihb | case6 a b iha ihb =>
    simp only [«eval/2»]
    refine bind_nx iha fun v => ?_
    simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    split
    · first | exact ihb | simp [NX]
    · first | exact ihb | simp [NX]
  | case7 c t e ihc ihe iht =>
    rw [eval_if]
    refine bind_nx ihc fun v => ?_
    split
    · exact iht
    · exact ihe
  | case8 x =>
    unfold «eval/2»
    split <;> simp_all [NX]

/-- What `integer?` claims: every value of the expression is an integer. -/
theorem integer_spec (x : Term) (h : «integer?/1» x = .ok Term.true) :
    ∀ env v, «eval/2» x env = .ok v → ∃ n, v = .integer n := by
  induction x using «integer?/1».induct with
  | case1 value =>
    intro env v hv
    simp only [«integer?/1»] at h
    simp only [«eval/2», pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    exact int_of _ h
  | case2 a b iha ihb | case3 a b iha ihb | case4 a b iha ihb =>
    intro env v hv
    simp only [«integer?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    simp only [«eval/2», bind, Except.bind] at hv
    cases ea : «eval/2» a env with
    | error _ => simp [ea] at hv
    | ok x =>
      cases eb : «eval/2» b env with
      | error _ => simp [ea, eb] at hv
      | ok y =>
        obtain ⟨m, rfl⟩ := iha ha env x ea
        obtain ⟨n, rfl⟩ := ihb hb env y eb
        simp [ea, eb, «apply_op/3»] at hv
        exact ⟨_, hv.symm⟩
  | case5 c t e iht ihe =>
    intro env v hv
    simp only [«integer?/1»] at h
    obtain ⟨ht, he⟩ := andAlso_true h
    rw [eval_if] at hv
    simp only [bind, Except.bind] at hv
    cases ec : «eval/2» c env with
    | error _ => simp [ec] at hv
    | ok cv =>
      simp only [ec] at hv
      split at hv
      · exact iht ht env v hv
      · exact ihe he env v hv
  | case6 x n1 n2 n3 n4 n5 =>
    exfalso
    unfold «integer?/1» at h
    split at h <;> simp_all

/-- A computation that returns a value. -/
abbrev Ret (r : Except Exception Term) : Prop := ∃ v, r = .ok v

theorem bind_ret {a : Except Exception Term} {f : Term → Except Exception Term}
    (ha : Ret a) (hf : ∀ v, Ret (f v)) : Ret (a >>= f) := by
  obtain ⟨v, rfl⟩ := ha
  simpa [bind, Except.bind] using hf v

theorem map_get_ret (m k : Term) (hm : Erlang.erlang.«is_map/1» m = .ok Term.true) :
    Ret (Elixir.Map.«get/2» m k) := by
  cases m <;> simp [Erlang.erlang.«is_map/1», Term.true, Term.false] at hm
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp only
  split <;> (try split) <;> simp [Ret]

/-- What `total?` claims: in an environment that is a map, the expression
returns. -/
theorem total_spec (x : Term) (h : «total?/1» x = .ok Term.true) :
    ∀ env, Erlang.erlang.«is_map/1» env = .ok Term.true → Ret («eval/2» x env) := by
  induction x using «total?/1».induct with
  | case1 value => intro env _; simp [«eval/2», Ret, pure, Except.pure]
  | case2 name =>
    intro env hm
    simp only [«eval/2»]
    exact map_get_ret _ _ hm
  | case3 a b iha ihb =>
    intro env hm
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    simp only [«eval/2»]
    exact bind_ret (iha ha env hm) fun _ => bind_ret (ihb hb env hm) fun _ => by
      simp [Ret, «apply_op/3», Erlang.erlang.«==/2»]
  | case4 a b iha ihb | case5 a b iha ihb | case6 a b iha ihb =>
    intro env hm
    simp only [«total?/1»] at h
    obtain ⟨h1, hib⟩ := andAlso_true h
    obtain ⟨h2, hia⟩ := andAlso_true h1
    obtain ⟨hta, htb⟩ := andAlso_true h2
    obtain ⟨va, ea⟩ := iha hta env hm
    obtain ⟨vb, eb⟩ := ihb htb env hm
    obtain ⟨n, rfl⟩ := integer_spec a hia env _ ea
    obtain ⟨k, rfl⟩ := integer_spec b hib env _ eb
    simp [Ret, «eval/2», ea, eb, «apply_op/3», bind, Except.bind]
  | case7 a ih =>
    intro env hm
    simp only [«total?/1»] at h
    simp only [«eval/2»]
    refine bind_ret (ih h env hm) fun v => ?_
    simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    split <;> simp [Ret]
  | case8 a b iha ihb | case9 a b iha ihb =>
    intro env hm
    simp only [«total?/1»] at h
    obtain ⟨ha, hb⟩ := andAlso_true h
    simp only [«eval/2»]
    refine bind_ret (iha ha env hm) fun v => ?_
    simp only [Lynx.Except.guard_eq, Lynx.Except.tryWith_ok]
    split
    · first | exact ihb hb env hm | simp [Ret]
    · first | exact ihb hb env hm | simp [Ret]
  | case10 c t e ihc iht ihe =>
    intro env hm
    simp only [«total?/1»] at h
    obtain ⟨h1, he⟩ := andAlso_true h
    obtain ⟨hc, ht⟩ := andAlso_true h1
    rw [eval_if]
    refine bind_ret (ihc hc env hm) fun v => ?_
    split
    · exact iht ht env hm
    · exact ihe he env hm
  | case11 x n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 =>
    exfalso
    unfold «total?/1» at h
    split at h
    all_goals first
      | exact n1 _ rfl | exact n2 _ rfl | exact n3 _ _ rfl | exact n4 _ _ rfl
      | exact n5 _ _ rfl | exact n6 _ _ rfl | exact n7 _ rfl | exact n8 _ _ rfl
      | exact n9 _ _ rfl | exact n10 _ _ _ rfl
      | simp [pure, Except.pure, Term.true] at h

theorem outcome_ok {x env v : Term} (h : «eval/2» x env = .ok v) :
    «outcome/2» x env = .ok (.tuple #[.atom "ok", v]) := by
  simp [«outcome/2», h, bind, Except.bind]

theorem outcome_error {x env : Term} {ex : Exception} (h : «eval/2» x env = .error ex)
    (nx : ex ≠ .exhausted) :
    «outcome/2» x env = .ok (.tuple #[Exception.classTerm ex, Exception.reason ex]) := by
  simp [«outcome/2», h, bind, Except.bind, Lynx.Except.tryWith_error _ _ _ nx]

/-- An expression's outcome is always a value: what `eval` raises is caught. -/
theorem outcome_ret (x env : Term) : Ret («outcome/2» x env) := by
  cases he : «eval/2» x env with
  | ok v => exact ⟨_, outcome_ok he⟩
  | error ex =>
    have nx : ex ≠ .exhausted := fun h => eval_nx x env (by rw [he, h])
    exact ⟨_, outcome_error he nx⟩

theorem integer_sound (e env : Term)
    (requires : «integer_sound:requires/2» e env = .ok Term.true) :
    «integer_sound:ensures/2» e env = .ok Term.true := by
  unfold «integer_sound:requires/2» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «integer_sound:ensures/2» «integer_or_raises?/2»
  cases he : «eval/2» e env with
  | ok v =>
    obtain ⟨n, rfl⟩ := integer_spec e hi env _ he
    simp [outcome_ok he, bind, Except.bind]
  | error ex =>
    have nx : ex ≠ .exhausted := fun h => eval_nx e env (by rw [he, h])
    rw [outcome_error he nx]
    cases ex <;> simp_all [bind, Except.bind, Exception.classTerm]

theorem total_sound (e env : Term)
    (requires : «total_sound:requires/2» e env = .ok Term.true) :
    «total_sound:ensures/2» e env = .ok Term.true := by
  unfold «total_sound:requires/2» at requires
  obtain ⟨hm, ht⟩ := andAlso_true requires
  obtain ⟨v, hv⟩ := total_spec e ht env hm
  unfold «total_sound:ensures/2» «returns?/2»
  simp [outcome_ok hv, bind, Except.bind]

/-- `x + 0 → x` keeps `eval` exactly, value or exception, for `x` whose
values are integers. -/
theorem eval_add_zero (e env : Term) (hi : «integer?/1» e = .ok Term.true) :
    «eval/2» (.tuple #[.atom "op", .atom "add", e, .tuple #[.atom "lit", .integer 0]]) env =
      «eval/2» e env := by
  cases he : «eval/2» e env with
  | ok v =>
    obtain ⟨n, rfl⟩ := integer_spec e hi env _ he
    simp [«eval/2», he, bind, Except.bind, «apply_op/3»]
  | error ex => simp [«eval/2», he, bind, Except.bind]

theorem add_zero (e env : Term)
    (requires : «add_zero:requires/2» e env = .ok Term.true) :
    «add_zero:ensures/2» e env = .ok Term.true := by
  unfold «add_zero:requires/2» at requires
  obtain ⟨-, hi⟩ := andAlso_true requires
  unfold «add_zero:ensures/2»
  have same : «outcome/2»
      (.tuple #[.atom "op", .atom "add", e, .tuple #[.atom "lit", .integer 0]]) env =
      «outcome/2» e env := by
    unfold «outcome/2»
    rw [eval_add_zero e env hi]
  rw [same]
  obtain ⟨o, ho⟩ := outcome_ret e env
  simp [ho, bind, Except.bind]

theorem mul_zero (e env : Term)
    (requires : «mul_zero:requires/2» e env = .ok Term.true) :
    «mul_zero:ensures/2» e env = .ok Term.true := by
  unfold «mul_zero:requires/2» at requires
  obtain ⟨h1, ht⟩ := andAlso_true requires
  obtain ⟨hm, hi⟩ := andAlso_true h1
  obtain ⟨v, hv⟩ := total_spec e ht env hm
  obtain ⟨n, rfl⟩ := integer_spec e hi env _ hv
  have he : «eval/2» (.tuple #[.atom "op", .atom "mul", e, .tuple #[.atom "lit", .integer 0]])
      env = .ok (.integer 0) := by
    simp [«eval/2», hv, bind, Except.bind, «apply_op/3»]
  unfold «mul_zero:ensures/2»
  simp [outcome_ok he, bind, Except.bind]

theorem replace_root (e n : Term) : «replace_root:ensures/2» e n = .ok Term.true := by
  simp [«replace_root:ensures/2», «replace/3», bind, Except.bind]

theorem bind_pure_ok {r : Except Exception Term} {f : Term → Term} {t : Term}
    (h : (r >>= fun x => pure (f x)) = .ok t) : ∃ x, r = .ok x ∧ t = f x := by
  cases r with
  | error _ => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, by simpa [bind, Except.bind, pure, Except.pure] using h.symm⟩

/-- Congruence: rewriting a subexpression to one that evaluates alike, in
every environment, leaves the whole expression evaluating alike. This
is what lets a rule proved at the root apply anywhere. -/
theorem replace_congr (t p a b : Term)
    (same : ∀ env, «eval/2» a env = «eval/2» b env) :
    ∀ ta tb, «replace/3» t p a = .ok ta → «replace/3» t p b = .ok tb →
      ∀ env, «eval/2» ta env = «eval/2» tb env := by
  induction t, p using «replace/3».induct with
  | case1 x =>
    intro ta tb ha hb env
    simp only [«replace/3», pure, Except.pure, Except.ok.injEq] at ha hb
    subst ha hb
    exact same env
  | case2 op x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case3 op x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case4 x path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case5 x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case6 x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case7 x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case8 x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [«eval/2», e]
  | case9 c x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [eval_if, e]
  | case10 c x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [eval_if, e]
  | case11 c x y path ih =>
    intro ta tb ha hb env
    simp only [«replace/3»] at ha hb
    obtain ⟨x1, h1, rfl⟩ := bind_pure_ok ha
    obtain ⟨x2, h2, rfl⟩ := bind_pure_ok hb
    have e := ih x1 x2 h1 h2
    simp only [eval_if, e]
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

end CoreLaws
