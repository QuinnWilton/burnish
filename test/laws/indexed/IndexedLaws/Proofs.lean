module

public import Elixir.Burnish.IndexedLawsTest
public import Erlang.program

@[expose] public section

/-!
`Burnish.Fusion` writes `Enum.map(Enum.with_index(xs), fn {x, i} -> body end)`
as `Enum.with_index(xs, fn x, i -> body end)` where `xs` is a proper
list. On a proper list both call the function on each element and its
index in turn and return the list of results (`indexed_list`), from
`Enum`'s own code. The pipeline calls it through its own closure, one
level deeper in the dispatcher, so the equation is stated for an `f`
whose calls stop depending on the depth past some `k`, at any depth past
`k`. The closure `fn {x, i} -> f.(x, i) end` stands for the rewritten
one, which binds the same variables to the same values.

The subjects `Burnish.Fusion` takes for proper lists are proved here
too: `Tuple.to_list/1` and `String.split/2` on a pattern that is a
binary other than `""` return one or raise.
-/

namespace IndexedLaws

open Lynx
open Elixir.Burnish.IndexedLawsTest

abbrev D (n : Nat) := Dispatcher.ofTable Erlang.program.fun_table n

/-- The pairs `Enum.with_index/1` builds, counting from `i`. -/
def pairs : List Term → Int → List Term
  | [], _ => []
  | x :: rest, i => .tuple #[x, .integer i] :: pairs rest (i + 1)

/-- `G` on each element and its index from `i`, in order, stopping at
the first that raises. -/
def run (G : Term → Term → Except Exception Term) : List Term → Int → Except Exception (List Term)
  | [], _ => pure []
  | x :: rest, i => do
    let y ← G x (.integer i)
    let ys ← run G rest (i + 1)
    pure (y :: ys)

theorem pairs_list (l : List Term) (i : Int) :
    Elixir.Enum.«with_index_list/2» (Term.list l) (.integer i) = .ok (Term.list (pairs l i)) := by
  induction l generalizing i with
  | nil => rw [Elixir.Enum.«with_index_list/2».eq_def]; rfl
  | cons x rest ih =>
    rw [Elixir.Enum.«with_index_list/2».eq_def]
    simp [Term.list, pairs, ih]

theorem run_list (d : Dispatcher) (f : Term) (G : Term → Term → Except Exception Term)
    (hG : ∀ x j, d.pure f #[x, j] = G x j) (l : List Term) (i : Int) :
    Elixir.Enum.«with_index_list/3» d (Term.list l) (.integer i) f =
      (run G l i >>= fun ys => pure (Term.list ys)) := by
  induction l generalizing i with
  | nil => rw [Elixir.Enum.«with_index_list/3».eq_def]; rfl
  | cons x rest ih =>
    rw [Elixir.Enum.«with_index_list/3».eq_def]
    simp only [run, hG]
    cases G x (.integer i) with
    | error e => rfl
    | ok y => simp [ih]

theorem closure_pure (m : Nat) (f p : Term) :
    (D (m + 1)).pure (.function false "Elixir.Burnish.IndexedLawsTest" "-indexed_map/2-fun-0-" 1 #[f]) #[p] =
      «-indexed_map/2-fun-0-/2» (D m) f p := by
  rw [Erlang.program.«Elixir.Burnish.IndexedLawsTest:-indexed_map/2-fun-0-/1».pure]

theorem mapM_pairs (d : Dispatcher) (f : Term) (G : Term → Term → Except Exception Term)
    (hG : ∀ x j, d.pure f #[x, j] = G x j) (l : List Term) (i : Int) :
    (pairs l i).mapM («-indexed_map/2-fun-0-/2» d f) = run G l i := by
  induction l generalizing i with
  | nil => rfl
  | cons x rest ih =>
    simp only [pairs, run, List.mapM_cons, ← ih]
    simp [«-indexed_map/2-fun-0-/2», hG]

theorem lmap_list (d : Dispatcher) (f : Term) (G : Term → Except Exception Term)
    (hG : ∀ x, d.pure f #[x] = G x)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) (l : List Term) :
    Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f = (l.mapM G >>= fun ys => pure (Term.list ys)) := by
  induction l with
  | nil =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp [Term.list, hf, Term.true]
  | cons x rest ih =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp only [List.mapM_cons, hG] at ih ⊢
    rw [ih]
    cases G x with
    | error e => rfl
    | ok y => cases List.mapM G rest <;> rfl

theorem map2_list (d : Dispatcher) (l : List Term) (f : Term) :
    Elixir.Enum.«map/2» d (Term.list l) f = Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f := by
  unfold Elixir.Enum.«map/2»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem integer_of_function (f : Term) (hf : Erlang.erlang.«is_function/2» f (.integer 2) = .ok Term.true) :
    Erlang.erlang.«is_integer/1» f = .ok Term.false := by
  cases f <;> simp_all [Erlang.erlang.«is_function/2», Erlang.erlang.«is_integer/1», Term.true, Term.false]

/-- On a proper list, indexing then mapping with `fn {x, i} -> f.(x, i) end`
is `Enum.with_index/2` with `f`, for a function whose calls no longer
depend on the depth past `k`, at any depth past `k`. -/
theorem indexed_list (k n : Nat) (l : List Term) (f : Term) (G : Term → Term → Except Exception Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 2) = .ok Term.true)
    (hs : ∀ m, k ≤ m → ∀ x j, (D m).pure f #[x, j] = G x j)
    (hn : k < n) :
    «indexed_map/2» (D n) (Term.list l) f = «indexed/2» (D n) (Term.list l) f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hi := integer_of_function f hf
  have hl : ∀ (l : List Term), Erlang.erlang.«is_list/1» (Term.list l) = .ok Term.true := by
    intro l; cases l <;> rfl
  simp only [«indexed_map/2», «indexed/2», Elixir.Enum.«with_index/1»]
  unfold Elixir.Enum.«with_index/2»
  have h0 : Erlang.erlang.«is_integer/1» (.integer 0) = .ok Term.true := rfl
  simp [Lynx.Except.andAlso_eq, hl, hi, hf, h0, Term.true, Term.false, pairs_list]
  rw [map2_list, lmap_list _ _ _ (closure_pure m f) (by rfl), mapM_pairs _ f G (hs m (by omega)),
    run_list _ f G (hs (m + 1) (by omega))]

/-! `Burnish.Fusion.list_calls/0` returns a proper list or raises. -/

/-- A proper list, or an exception other than running out. -/
abbrev ListOrRaises (r : Except Exception Term) : Prop :=
  (∃ l, r = .ok (Term.list l)) ∨ ∃ e, r = .error e ∧ e ≠ .exhausted

theorem proper_list (l : List Term) : «proper_list?/1» (Term.list l) = .ok Term.true := by
  induction l with
  | nil => rw [«proper_list?/1».eq_def]; rfl
  | cons x rest ih => rw [«proper_list?/1».eq_def]; exact ih

/-- `try do proper_list?(r) catch _, _ -> true end`, for an `r` that is a
proper list or raises. -/
theorem listed_of {r : Except Exception Term} {handler : Exception → Except Exception Term}
    (h : ListOrRaises r) (hh : ∀ e, handler e = .ok Term.true) :
    Lynx.Except.tryWith (do let l ← r; «proper_list?/1» l) (fun x => pure x) handler = .ok Term.true := by
  rcases h with ⟨l, rfl⟩ | ⟨e, rfl, ne⟩
  · simp [proper_list, pure, Except.pure]
  · simp [Lynx.Except.tryWith_error _ _ _ ne, hh]

theorem to_list_list (t : Term) : «to_list_list:ensures/1» t = .ok Term.true := by
  simp only [«to_list_list:ensures/1», «to_list_list?/1»]
  refine listed_of ?_ fun _ => rfl
  cases t <;> first | exact Or.inl ⟨_, rfl⟩ | simp [ListOrRaises, Erlang.erlang.«tuple_to_list/1»]

theorem lor_of {r : Except Exception Term} (h : ∀ v, r = .ok v → ∃ l, v = Term.list l)
    (he : ∀ e, r = .error e → e ≠ .exhausted) : ListOrRaises r := by
  cases r with
  | ok v => obtain ⟨l, rfl⟩ := h v rfl; exact Or.inl ⟨l, rfl⟩
  | error e => exact Or.inr ⟨e, rfl, he e rfl⟩

theorem binary_split_shape (s o : Term) (b : ByteArray) (h : Term.Bitstring.Valid b 0) :
    ListOrRaises (Erlang.binary.«split/3» s (.bitstring b 0 h) o) := by
  apply lor_of
  · intro v
    unfold Erlang.binary.«split/3»
    repeat' split
    all_goals intro hv
    all_goals (try simp only [*] at hv)
    all_goals (try split at hv)
    all_goals first
      | (injection hv with hv; exact ⟨_, hv.symm⟩)
      | simp [Binary.badarg, Binary.unsupported] at hv
  · intro e
    unfold Erlang.binary.«split/3»
    repeat' split
    all_goals intro he
    all_goals (try simp only [*] at he)
    all_goals (try split at he)
    all_goals first
      | simp at he
      | (simp only [Binary.badarg, Binary.unsupported, Except.error.injEq] at he; subst he; simp)

theorem split_shape (d : Dispatcher) (s p : Term) (requires : «split_list:requires/2» s p = .ok Term.true) :
    ListOrRaises (Elixir.String.«split/2» d s p) := by
  unfold «split_list:requires/2» at requires
  cases p with
  | bitstring b n h =>
    rcases b with ⟨⟨_ | ⟨c, cs⟩⟩⟩
    · rcases n with ⟨_ | n, hn⟩ <;> simp [Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1»,
        Erlang.erlang.«byte_size/1», ByteArray.size, Term.true, Term.false] at requires
    rcases n with ⟨_ | n, hn⟩
    · unfold Elixir.String.«split/2» Elixir.String.«split/3»
      cases s with
      | bitstring sb sn sh =>
        rcases sn with ⟨_ | sn, hsn⟩
        · have hk : ∀ k, Erlang.lists.«keyfind/3» k (.integer 1) .nil = .ok Term.false := by
            intro k; rw [Erlang.lists.«keyfind/3».eq_def]; simp
          simp [Term.getMapKeys, Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1»,
            Erlang.erlang.«is_list/1», Elixir.Keyword.«get/3», Term.true, Term.false, hk]
          exact binary_split_shape _ _ _ _
        · simp [Term.getMapKeys, Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1»,
            Term.true, Term.false, ListOrRaises]
      | _ =>
        simp [Term.getMapKeys, Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1»,
          Term.true, Term.false, ListOrRaises]
    · simp [Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1», Term.true, Term.false] at requires
  | _ => simp [Lynx.Except.andAlso_eq, Erlang.erlang.«is_binary/1», Term.true] at requires

theorem split_list (d : Dispatcher) (s p : Term) (requires : «split_list:requires/2» s p = .ok Term.true) :
    «split_list:ensures/2» d s p = .ok Term.true := by
  simp only [«split_list:ensures/2», «split_list?/1»]
  exact listed_of (split_shape d s p requires) fun _ => rfl

end IndexedLaws
