module

public import Elixir.Burnish.CallsLawsTest
public import Sides

@[expose] public section

/-!
Rules about calls the corpus holds. Each is sound because of what the
call returns, whatever its arguments: `is_map_key/2` and
`:lists.keymember/3` return a boolean or raise, so comparing their
result with `true`, or testing its truthiness, changes nothing.
`length(xs) == 0 → xs == []` is not sound even for lists: `length/1`
raises on an improper list, which `xs == []` does not.
-/

namespace CallsLaws

-- One simp call serves several cases, each needing part of its list.
set_option linter.unusedSimpArgs false

open Lynx
open Sides
open Elixir.Burnish.CallsLawsTest

theorem has_key_true (m k : Term) : «has_key_true:ensures/2» m k = .ok Term.true :=
  same_of_eq
    (by
      cases m <;>
        simp [«has_key_true_lhs/1», «has_key_true_rhs/1», Erlang.erlang.«is_map_key/2»,
          Erlang.erlang.«==/2»] <;>
        split <;> simp_all [Term.true, Term.false])
    (by
      cases m <;>
        simp [«has_key_true_lhs/1», Erlang.erlang.«is_map_key/2», Erlang.erlang.«==/2»])

theorem has_key_not_not (m k : Term) : «has_key_not_not:ensures/2» m k = .ok Term.true := by
  refine same_of_eq ?_ ?_
  all_goals
    cases m <;> simp [«has_key_not_not_lhs/1», «has_key_not_not_rhs/1»,
      Erlang.erlang.«is_map_key/2»]
  all_goals
    rename_i es
    cases h : Term.mapLookup es k <;> simp [h, Term.true, Term.false]

/-! `Keyword.has_key?/2`: `:lists.keyfind/3` finds a tuple, finds
nothing, or raises; so `keymember/3` returns a boolean or raises. -/

/-- A boolean, or an exception other than running out. -/
abbrev BoolOrRaises (r : Except Exception Term) : Prop :=
  r = .ok Term.true ∨ r = .ok Term.false ∨ ∃ e, r = .error e ∧ e ≠ .exhausted

theorem keyfind_shape (k : Term) : (l : Term) →
    Erlang.lists.«keyfind/3» k (.integer 1) l = .ok Term.false ∨
      (∃ t, Erlang.lists.«keyfind/3» k (.integer 1) l = .ok (.tuple t)) ∨
      ∃ e, Erlang.lists.«keyfind/3» k (.integer 1) l = .error e ∧ e ≠ .exhausted
  | .cons h t => by
    have ih := keyfind_shape k t
    rw [Erlang.lists.«keyfind/3».eq_def]
    simp only [show ¬((1 : Int) < 1 ∨ 2 ^ 59 ≤ (1 : Int)) by decide, ite_false]
    repeat' split
    all_goals first | exact ih | exact .inr (.inl ⟨_, rfl⟩) | (simp_all; done)
  | .nil => by simp [Erlang.lists.«keyfind/3», Term.false]
  | .integer _ | .float _ | .atom _ | .reference _ | .function .. | .pid _ | .tuple _ | .map _
  | .bitstring .. => by simp [Erlang.lists.«keyfind/3»]

theorem keymember_shape (k l : Term) :
    BoolOrRaises (Erlang.lists.«keymember/3» k (.integer 1) l) := by
  unfold Erlang.lists.«keymember/3»
  rcases keyfind_shape k l with h | ⟨t, h⟩ | ⟨e, h, ne⟩ <;> rw [h] <;> simp_all [BoolOrRaises]

theorem has_key_shape (kw k : Term) : BoolOrRaises (Elixir.Keyword.«has_key?/2» kw k) := by
  unfold Elixir.Keyword.«has_key?/2»
  dsimp only
  cases kw <;> cases k <;>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«is_atom/1», BoolOrRaises]
  all_goals exact keymember_shape _ _

theorem eq_true_of_shape {r : Except Exception Term} (h : BoolOrRaises r) :
    (do let b ← r; Erlang.erlang.«==/2» b (.atom "true")) = r ∧ r ≠ .error .exhausted := by
  rcases h with rfl | rfl | ⟨e, rfl, ne⟩ <;> simp_all [Erlang.erlang.«==/2», Term.true, Term.false]

theorem keyword_true (kw k : Term) : «keyword_true:ensures/2» kw k = .ok Term.true := by
  have := eq_true_of_shape (has_key_shape kw k)
  refine same_of_eq (by simpa [«keyword_true_lhs/1», «keyword_true_rhs/1»] using this.1) ?_
  simp only [«keyword_true_lhs/1»]
  rw [this.1]
  exact this.2

/-! `length(xs) == 0 → xs == []` holds for proper lists only. -/

theorem length_proper (xs : Term) (h : «proper_list?/1» xs = .ok Term.true) :
    ∃ n : Int, Erlang.erlang.«length/1» xs = .ok (.integer n) ∧ 0 ≤ n ∧ (n = 0 ↔ xs = .nil) := by
  induction xs using «proper_list?/1».induct with
  | case1 => exact ⟨0, by simp [Erlang.erlang.«length/1»], by omega, by simp⟩
  | case2 hd tl ih =>
    obtain ⟨n, hn, h0, -⟩ := ih (by simpa [«proper_list?/1»] using h)
    refine ⟨n + 1, by simp [Erlang.erlang.«length/1», hn], by omega, by simp; omega⟩
  | case3 x n1 n2 =>
    unfold «proper_list?/1» at h
    split at h
    · exact (n1 rfl).elim
    · exact (n2 _ _ rfl).elim
    · simp [Term.true] at h

theorem length_zero_proper (xs : Term) (h : «length_zero_proper:requires/1» xs = .ok Term.true) :
    «length_zero_proper:ensures/1» xs = .ok Term.true := by
  obtain ⟨n, hn, -, hz⟩ := length_proper xs h
  refine same_of_eq ?_ (by simp [«length_zero_lhs/1», hn])
  simp only [«length_zero_lhs/1», «length_zero_rhs/1», hn, Lynx.Except.ok_bind]
  by_cases h0 : n = 0
  · subst h0
    simp [hz.mp rfl]
  · cases xs <;> simp_all [Erlang.erlang.«==/2»]

/-- `[1 | 2]`: `length/1` raises `badarg`, while `[1 | 2] == []` is false. -/
theorem length_zero_wrong :
    «length_zero?/1» (.cons (.integer 1) (.integer 2)) = .ok Term.false := by
  simp [«length_zero?/1», «length_zero_lhs/1», «length_zero_rhs/1»,
    Erlang.erlang.«length/1», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»,
    Exception.classTerm, Exception.reason]
  decide

/-! The calls `Burnish.Core.returns_boolean?/1` names return a boolean
or raise, whatever their arguments. -/

/-- `try do is_boolean(r) catch _, _ -> true end`, for an `r` that is a
boolean or raises. -/
theorem typed_of {r : Except Exception Term} {handler : Exception → Except Exception Term}
    (h : BoolOrRaises r) (hh : ∀ e, handler e = .ok Term.true) :
    Lynx.Except.tryWith (do let b ← r; Erlang.erlang.«is_boolean/1» b) (fun x => pure x)
      handler = .ok Term.true := by
  rcases h with rfl | rfl | ⟨e, rfl, ne⟩
  · simp [Erlang.erlang.«is_boolean/1», Term.true, pure, Except.pure]
  · simp [Erlang.erlang.«is_boolean/1», Term.false, Term.true, pure, Except.pure]
  · simp [Lynx.Except.tryWith_error _ _ _ ne, hh]

/-- A computation that gives `Term.true` or `Term.false`. -/
theorem bool_ite {p : Prop} [Decidable p] :
    BoolOrRaises (.ok (if p then Term.true else Term.false)) := by
  split <;> simp [BoolOrRaises]

theorem is_atom_boolean (x : Term) : «is_atom_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_atom_boolean:ensures/1», «is_atom_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_atom/1»
  split <;> simp [BoolOrRaises]

theorem is_binary_boolean (x : Term) : «is_binary_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_binary_boolean:ensures/1», «is_binary_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_binary/1»
  split <;> simp [BoolOrRaises]

theorem is_bitstring_boolean (x : Term) : «is_bitstring_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_bitstring_boolean:ensures/1», «is_bitstring_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_bitstring/1»
  split <;> simp [BoolOrRaises]

theorem is_boolean_boolean (x : Term) : «is_boolean_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_boolean_boolean:ensures/1», «is_boolean_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_boolean/1»
  split <;> simp [BoolOrRaises]

theorem is_float_boolean (x : Term) : «is_float_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_float_boolean:ensures/1», «is_float_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_float/1»
  split <;> simp [BoolOrRaises]

theorem is_function_boolean (x : Term) : «is_function_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_function_boolean:ensures/1», «is_function_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_function/1»
  split <;> simp [BoolOrRaises]

theorem is_integer_boolean (x : Term) : «is_integer_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_integer_boolean:ensures/1», «is_integer_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_integer/1»
  split <;> simp [BoolOrRaises]

theorem is_list_boolean (x : Term) : «is_list_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_list_boolean:ensures/1», «is_list_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_list/1»
  split <;> simp [BoolOrRaises]

theorem is_map_boolean (x : Term) : «is_map_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_map_boolean:ensures/1», «is_map_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_map/1»
  split <;> simp [BoolOrRaises]

theorem is_number_boolean (x : Term) : «is_number_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_number_boolean:ensures/1», «is_number_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_number/1»
  split <;> simp [BoolOrRaises]

theorem is_pid_boolean (x : Term) : «is_pid_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_pid_boolean:ensures/1», «is_pid_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_pid/1»
  split <;> simp [BoolOrRaises]

theorem is_port_boolean (x : Term) : «is_port_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_port_boolean:ensures/1», «is_port_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  simp [BoolOrRaises]

theorem is_reference_boolean (x : Term) : «is_reference_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_reference_boolean:ensures/1», «is_reference_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_reference/1»
  split <;> simp [BoolOrRaises]

theorem is_tuple_boolean (x : Term) : «is_tuple_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_tuple_boolean:ensures/1», «is_tuple_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_tuple/1»
  split <;> simp [BoolOrRaises]

theorem not_boolean (x : Term) : «not_boolean:ensures/1» x = .ok Term.true := by
  simp only [«not_boolean:ensures/1», «not_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«not/1»
  split <;> simp [BoolOrRaises]

theorem exact_boolean (x y : Term) : «exact_boolean:ensures/2» x y = .ok Term.true := by
  simp only [«exact_boolean:ensures/2», «exact_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«=:=/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem not_exact_boolean (x y : Term) : «not_exact_boolean:ensures/2» x y = .ok Term.true := by
  simp only [«not_exact_boolean:ensures/2», «not_exact_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«=/=/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem is_map_key_boolean (x y : Term) : «is_map_key_boolean:ensures/2» x y = .ok Term.true := by
  simp only [«is_map_key_boolean:ensures/2», «is_map_key_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_map_key/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem map_has_key_boolean (x y : Term) : «map_has_key_boolean:ensures/2» x y = .ok Term.true := by
  simp only [«map_has_key_boolean:ensures/2», «map_has_key_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_map_key/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem is_function_arity_boolean (x y : Term) : «is_function_arity_boolean:ensures/2» x y = .ok Term.true := by
  simp only [«is_function_arity_boolean:ensures/2», «is_function_arity_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«is_function/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem is_nil_boolean (x : Term) : «is_nil_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_nil_boolean:ensures/1», «is_nil_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Erlang.erlang.«==/2»
  repeat' split
  all_goals simp [BoolOrRaises]

theorem keyword_has_key_boolean (kw k : Term) :
    «keyword_has_key_boolean:ensures/2» kw k = .ok Term.true := by
  simp only [«keyword_has_key_boolean:ensures/2», «keyword_has_key_boolean?/1»]
  exact typed_of (has_key_shape kw k) fun _ => rfl

theorem keyword_shape (kw : Term) : BoolOrRaises (Elixir.Keyword.«keyword?/1» kw) := by
  induction kw using Elixir.Keyword.«keyword?/1».induct with
  | case1 _ _ _ ih => rw [Elixir.Keyword.«keyword?/1».eq_def]; simpa using ih
  | case2 => simp [Elixir.Keyword.«keyword?/1», BoolOrRaises, Term.true, pure, Except.pure]
  | case3 x n1 n2 =>
    rw [Elixir.Keyword.«keyword?/1».eq_def]
    split
    · exact (n1 _ _ _ rfl).elim
    · exact (n2 rfl).elim
    · simp [BoolOrRaises, Term.false, pure, Except.pure]

theorem keyword_boolean (kw : Term) : «keyword_boolean:ensures/1» kw = .ok Term.true := by
  simp only [«keyword_boolean:ensures/1», «keyword_boolean?/1»]
  exact typed_of (keyword_shape kw) fun _ => rfl

theorem is_struct_boolean (x : Term) : «is_struct_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_struct_boolean:ensures/1», «is_struct_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  repeat' split
  all_goals simp [Lynx.Except.guard, Erlang.erlang.«is_atom/1», BoolOrRaises, pure, Except.pure]
  all_goals (try split) <;> simp [BoolOrRaises, Term.true, Term.false]

theorem is_exception_boolean (x : Term) : «is_exception_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_exception_boolean:ensures/1», «is_exception_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  repeat' split
  all_goals simp [Lynx.Except.guard, Erlang.erlang.«is_atom/1», BoolOrRaises, pure, Except.pure]
  all_goals (try split) <;> simp [BoolOrRaises, Term.true, Term.false]

/-- `keyfind/3` at any position finds `false`, a tuple, or raises. -/
theorem keyfind_any (k p : Term) : (l : Term) →
    Erlang.lists.«keyfind/3» k p l = .ok Term.false ∨
      (∃ t, Erlang.lists.«keyfind/3» k p l = .ok (.tuple t)) ∨
      ∃ e, Erlang.lists.«keyfind/3» k p l = .error e ∧ e ≠ .exhausted
  | .cons h t => by
    have ih := keyfind_any k p t
    rw [Erlang.lists.«keyfind/3».eq_def]
    repeat' split
    all_goals first | exact ih | exact .inr (.inl ⟨_, rfl⟩) | (simp_all; done)
  | .nil => by
    rw [Erlang.lists.«keyfind/3».eq_def]
    repeat' split
    all_goals simp_all
  | .integer _ | .float _ | .atom _ | .reference _ | .function .. | .pid _ | .tuple _ | .map _
  | .bitstring .. => by simp [Erlang.lists.«keyfind/3»]

theorem keymember_any (k p l : Term) : BoolOrRaises (Erlang.lists.«keymember/3» k p l) := by
  unfold Erlang.lists.«keymember/3»
  rcases keyfind_any k p l with h | ⟨t, h⟩ | ⟨e, h, ne⟩ <;> rw [h] <;> simp_all [BoolOrRaises]

theorem keymember_boolean (l k p : Term) : «keymember_boolean:ensures/3» l k p = .ok Term.true := by
  simp only [«keymember_boolean:ensures/3», «keymember_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Elixir.List.«keymember?/3»
  split
  · rename_i n
    simp only [Erlang.erlang.«+/2_integers», bind, Except.bind]
    exact keymember_any _ _ _
  · simp [BoolOrRaises]

theorem map_equal_boolean (a b : Term) : «map_equal_boolean:ensures/2» a b = .ok Term.true := by
  simp only [«map_equal_boolean:ensures/2», «map_equal_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  unfold Elixir.Map.«equal?/2»
  split
  · simp only [Erlang.erlang.«=:=/2»]
    split <;> simp [BoolOrRaises]
  · simp [BoolOrRaises]

theorem is_even_boolean (x : Term) : «is_even_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_even_boolean:ensures/1», «is_even_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  cases x <;> simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, BoolOrRaises,
    Erlang.erlang.«band/2», Erlang.erlang.«==/2»]
  all_goals (rename_i n; cases n <;> simp only [bind, Except.bind] <;> split <;> simp)

theorem is_odd_boolean (x : Term) : «is_odd_boolean:ensures/1» x = .ok Term.true := by
  simp only [«is_odd_boolean:ensures/1», «is_odd_boolean?/1»]
  refine typed_of ?_ fun _ => rfl
  cases x <;> simp [Erlang.erlang.«is_integer/1», Lynx.Except.andAlso, BoolOrRaises,
    Erlang.erlang.«band/2», Erlang.erlang.«==/2»]
  all_goals (rename_i n; cases n <;> simp only [bind, Except.bind] <;> split <;> simp)

/-! The String predicates `Burnish.Core.returns_boolean?/1` names with a
literal string as their pattern: for a binary pattern, each returns a
boolean or raises, whatever its subject. `starts_with?/2` and
`ends_with?/2` compare the pattern with a part of the subject, which
`binary_part/3` takes in range or raises `badarg` for; `contains?/2`
asks `:binary.match/2`, which answers a binary pattern, raising
`badarg` for an empty one, which `"" == contents` keeps it from. -/

theorem starts_with_shape (d : Dispatcher) (s p : Term)
    (hp : Erlang.erlang.«is_binary/1» p = .ok Term.true) :
    BoolOrRaises (Elixir.String.«starts_with?/2» d s p) := by
  unfold Elixir.String.«starts_with?/2»
  unfold Erlang.erlang.«is_binary/1» at hp
  split at hp
  case h_2 => simp [Term.true, Term.false] at hp
  rename_i pb pv
  dsimp only
  unfold Erlang.erlang.«is_binary/1»
  split
  · simp [Term.true, Erlang.erlang.«byte_size/1»]
    split
    · rename_i hle
      have hn : ¬ ((pb.size : Int) < 0) := by omega
      simp only [Erlang.erlang.«binary_part/3», hn, ite_false, bind, Except.bind, Erlang.erlang.«==/2»]
      split
      · rename_i heq
        split at heq <;> simp_all [MonadExceptOf.throw, BoolOrRaises] <;> (subst_vars; simp)
      · split <;> simp [BoolOrRaises, Term.true, Term.false]
    · simp [BoolOrRaises, Term.false]
  · simp [Term.false, Lynx.Except.andAlso, BoolOrRaises]

theorem contains_shape (s p : Term)
    (hp : Erlang.erlang.«is_binary/1» p = .ok Term.true) :
    BoolOrRaises (Elixir.String.«contains?/2» s p) := by
  unfold Elixir.String.«contains?/2»
  unfold Erlang.erlang.«is_binary/1» at hp
  split at hp
  case h_2 => simp [Term.true, Term.false] at hp
  rename_i pb pv
  dsimp only
  simp [Erlang.erlang.«is_list/1», Lynx.Except.andAlso, Erlang.erlang.«is_binary/1»]
  split
  · simp [Term.true, Term.false, Erlang.binary.«match/2», Erlang.binary.«match/3», Lynx.Binary.bytes?,
      Lynx.Binary.patterns?, Lynx.Binary.matchScope?, Erlang.erlang.«/=/2», Erlang.erlang.«==/2»,
      Lynx.Except.orElse]
    repeat' split
    all_goals simp_all [BoolOrRaises, Lynx.Binary.unsupported, Lynx.Binary.badarg, Term.true, Term.false]
  · simp [BoolOrRaises]

theorem ends_with_shape (d : Dispatcher) (s p : Term)
    (hp : Erlang.erlang.«is_binary/1» p = .ok Term.true) :
    BoolOrRaises (Elixir.String.«ends_with?/2» d s p) := by
  unfold Elixir.String.«ends_with?/2»
  unfold Erlang.erlang.«is_binary/1» at hp
  split at hp
  case h_2 => simp [Term.true, Term.false] at hp
  rename_i pb pv
  dsimp only
  unfold Erlang.erlang.«is_binary/1»
  split
  · simp [Term.true, Erlang.erlang.«byte_size/1»]
    split
    · have hn : ¬ ((pb.size : Int) < 0) := by omega
      simp only [Erlang.erlang.«binary_part/3», hn, ite_false, bind, Except.bind, Erlang.erlang.«==/2»]
      split
      · rename_i heq
        split at heq <;> simp_all [MonadExceptOf.throw, BoolOrRaises] <;> (subst_vars; simp)
      · split <;> simp [BoolOrRaises, Term.true, Term.false]
    · simp [BoolOrRaises, Term.false]
  · simp [Term.false, Lynx.Except.andAlso, BoolOrRaises]

theorem starts_with_boolean (d : Dispatcher) (s p : Term)
    (requires : «starts_with_boolean:requires/2» s p = .ok Term.true) :
    «starts_with_boolean:ensures/2» d s p = .ok Term.true := by
  simp only [«starts_with_boolean:ensures/2», «starts_with_boolean?/1»]
  exact typed_of (starts_with_shape d s p requires) fun _ => rfl

theorem ends_with_boolean (d : Dispatcher) (s p : Term)
    (requires : «ends_with_boolean:requires/2» s p = .ok Term.true) :
    «ends_with_boolean:ensures/2» d s p = .ok Term.true := by
  simp only [«ends_with_boolean:ensures/2», «ends_with_boolean?/1»]
  exact typed_of (ends_with_shape d s p requires) fun _ => rfl

theorem contains_boolean (s p : Term)
    (requires : «contains_boolean:requires/2» s p = .ok Term.true) :
    «contains_boolean:ensures/2» s p = .ok Term.true := by
  simp only [«contains_boolean:ensures/2», «contains_boolean?/1»]
  exact typed_of (contains_shape s p requires) fun _ => rfl

end CallsLaws
