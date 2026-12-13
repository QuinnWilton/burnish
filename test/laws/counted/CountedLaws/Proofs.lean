module

public import Elixir.Burnish.CountedLawsTest
public import Erlang.program

@[expose] public section

/-!
`Burnish.Fusion` writes a list `Enum.reduce/3` counts into `%{}` with
`Map.update(acc, key, 1, &(&1 + 1))` as `Enum.frequencies_by/2`, or
`Enum.frequencies/1` where the key is the element, and a count of what
`Enum.map/2` returns as a count by the function. Each side runs one
step per element from `%{}`, and from a map of integer counts (`Counts`)
`Map.update/4` adding one is `Enum.frequencies/1`'s own step (`Freq`),
which returns another such map and never raises. So the steps agree on
every accumulator either side reaches, and a count can wait for the
function's calls, as `Enum.map/2` makes them all first. The key and the
function are called one level deeper in the dispatcher on one side than
on the other, so the equations are stated for functions whose calls stop
depending on the depth past some `k`.
-/

namespace CountedLaws

open Lynx
open Elixir.Burnish.CountedLawsTest

abbrev D (n : Nat) := Dispatcher.ofTable Erlang.program.fun_table n

/-- A map of integer counts. -/
def Counts (acc : Term) : Prop :=
  ∃ e, acc = .map e ∧ ∀ q v, Term.mapLookup e q = some v → ∃ i : Int, v = .integer i

/-- Each element's step in turn. -/
def count (S : Term → Term → Except Exception Term) : List Term → Term → Except Exception Term
  | [], acc => pure acc
  | x :: rest, acc => S x acc >>= count S rest

/-- `Enum.frequencies/1`'s step. -/
abbrev Freq (key acc : Term) : Except Exception Term := Elixir.Enum.«-frequencies/1-fun-0-/2» key acc

theorem counts_empty : Counts (.map []) := ⟨[], rfl, fun q v h => by simp [Term.mapLookup] at h⟩

theorem counts_put (e : List (Term × Term)) (key : Term) (i : Int)
    (he : ∀ q v, Term.mapLookup e q = some v → ∃ i : Int, v = .integer i) :
    Counts (.map (Term.mapPut key (.integer i) e)) := by
  refine ⟨_, rfl, fun q v hq => ?_⟩
  rw [Term.mapLookup_mapPut] at hq
  split at hq
  · cases hq; exact ⟨i, rfl⟩
  · exact he q v hq

theorem found_some {e : List (Term × Term)} {key v : Term} (h : Term.mapLookup e key = some v) :
    (e.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).isSome = true := by
  unfold Term.mapLookup at h
  cases hf : e.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1) with
  | none => rw [hf] at h; cases h
  | some p => rfl

/-- From a map of counts, the step returns another. -/
theorem freq_counts (key acc : Term) (hc : Counts acc) :
    ∃ acc', Freq key acc = .ok acc' ∧ Counts acc' := by
  obtain ⟨e, rfl, he⟩ := hc
  unfold Freq Elixir.Enum.«-frequencies/1-fun-0-/2»
  simp only [Term.getMapKeys_single]
  cases h : Term.mapLookup e key with
  | none =>
    exact ⟨_, by simp [Erlang.maps.«put/3»], counts_put e key 1 he⟩
  | some v =>
    obtain ⟨i, rfl⟩ := he _ _ h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (found_some h)
    refine ⟨_, ?_, counts_put e key (i + 1) he⟩
    simp [Erlang.erlang.«is_map/1», Term.true, Erlang.maps.«update/3»]
    exact ⟨p.1, ⟨p.2, List.mem_of_find?_eq_some hp⟩, by simpa [Term.equalExact_eq_decide] using List.find?_some hp⟩

/-- On a map of counts, `Map.update/4` adding one from `1` is the step. -/
theorem update_freq (d : Dispatcher) (incr key acc : Term)
    (hi : ∀ v, d.pure incr #[v] = Erlang.erlang.«+/2» v (.integer 1))
    (hf : Erlang.erlang.«is_function/2» incr (.integer 1) = .ok Term.true) (hc : Counts acc) :
    Elixir.Map.«update/4» d acc key (.integer 1) incr = Freq key acc := by
  obtain ⟨e, rfl, he⟩ := hc
  unfold Freq Elixir.Enum.«-frequencies/1-fun-0-/2» Elixir.Map.«update/4»
  simp only [Term.getMapKeys_single]
  cases h : Term.mapLookup e key with
  | none => simp [hf, Term.true]
  | some v =>
    obtain ⟨i, rfl⟩ := he _ _ h
    simp [hf, hi, Term.true]

theorem frequencies_by_step (d : Dispatcher) (kf x acc : Term) :
    Elixir.Enum.«-frequencies_by/2-fun-0-/3» d kf x acc = (d.pure kf #[x] >>= fun key => Freq key acc) := by
  unfold Elixir.Enum.«-frequencies_by/2-fun-0-/3» Freq Elixir.Enum.«-frequencies/1-fun-0-/2»
  rfl

theorem reduce_count (d : Dispatcher) (fn : Term)
    (hf : Erlang.erlang.«is_function/2» fn (.integer 2) = .ok Term.true) (l : List Term) :
    ∀ acc, Elixir.Enum.«reduce/3» d (Term.list l) acc fn = count (fun x acc => d.pure fn #[x, acc]) l acc := by
  have foldl : ∀ acc, Elixir.Enum.«-reduce/3-lists^foldl/2-/3» d (Term.list l) acc fn =
      count (fun x acc => d.pure fn #[x, acc]) l acc := by
    induction l with
    | nil => intro acc; rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]; simp [Term.list, count, hf, Term.true]
    | cons x rest ih => intro acc; rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]; simp only [Term.list, count, ih]
  intro acc
  rw [← foldl]
  unfold Elixir.Enum.«reduce/3»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem frequencies_count (n : Nat) (l : List Term) :
    Elixir.Enum.«frequencies/1» (D n) (Term.list l) = count Freq l (.map []) := by
  have foldl : ∀ acc, Elixir.Enum.«-frequencies/1-lists^foldl/2-/3» (D n) (Term.list l) acc
      (.function false "Elixir.Enum" "-frequencies/1-fun-0-" 2 #[]) = count Freq l acc := by
    induction l with
    | nil =>
      intro acc; rw [Elixir.Enum.«-frequencies/1-lists^foldl/2-/3».eq_def]
      simp [Term.list, count, Erlang.erlang.«is_function/2», Term.true]
    | cons x rest ih =>
      intro acc; rw [Elixir.Enum.«-frequencies/1-lists^foldl/2-/3».eq_def]
      simp only [Term.list, count, ih, Erlang.program.«Elixir.Enum:-frequencies/1-fun-0-/2».pure]
  rw [← foldl]
  unfold Elixir.Enum.«frequencies/1»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

theorem frequencies_by_count (n : Nat) (l : List Term) (kf : Term) (hk : ∃ e m a c, kf = .function e m "-by/2-fun-0-" a c) :
    Elixir.Enum.«frequencies_by/2» (D (n + 1)) (Term.list l) kf =
      count (fun x acc => (D n).pure kf #[x] >>= fun key => Freq key acc) l (.map []) := by
  obtain ⟨e, m, a, c, rfl⟩ := hk
  have foldl : ∀ acc, Elixir.Enum.«-frequencies_by/2-lists^foldl/2-/3» (D (n + 1)) (Term.list l) acc
      (.function false "Elixir.Enum" "-frequencies_by/2-fun-0-" 2 #[.function e m "-by/2-fun-0-" a c]) =
      count (fun x acc => (D n).pure (.function e m "-by/2-fun-0-" a c) #[x] >>= fun key => Freq key acc) l acc := by
    induction l with
    | nil =>
      intro acc; rw [Elixir.Enum.«-frequencies_by/2-lists^foldl/2-/3».eq_def]
      simp [Term.list, count, Erlang.erlang.«is_function/2», Term.true]
    | cons x rest ih =>
      intro acc; rw [Elixir.Enum.«-frequencies_by/2-lists^foldl/2-/3».eq_def]
      simp only [Term.list, count, ih, Erlang.program.«Elixir.Enum:-frequencies_by/2-fun-0-/2».pure,
        frequencies_by_step, bind_assoc]
  rw [← foldl]
  unfold Elixir.Enum.«frequencies_by/2»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

/-- Steps that agree on every map of counts, the second keeping to
them, count alike from one. -/
theorem count_congr (S T : Term → Term → Except Exception Term)
    (h : ∀ x acc, Counts acc → S x acc = T x acc)
    (hc : ∀ x acc, Counts acc → ∀ r, T x acc = .ok r → Counts r) (l : List Term) :
    ∀ acc, Counts acc → count S l acc = count T l acc := by
  induction l with
  | nil => intro acc _; rfl
  | cons x rest ih =>
    intro acc hacc
    simp only [count, h x acc hacc]
    cases hT : T x acc with
    | error e => rfl
    | ok r => exact ih r (hc x acc hacc r hT)

theorem keyed_counts (G : Term → Except Exception Term) (x acc : Term) (hacc : Counts acc) (r : Term)
    (h : (G x >>= fun key => Freq key acc) = .ok r) : Counts r := by
  cases hG : G x with
  | error e => simp [hG, bind, Except.bind] at h
  | ok key =>
    obtain ⟨acc', hf, hc⟩ := freq_counts key acc hacc
    simp [hG, hf, bind, Except.bind] at h
    exact h ▸ hc

/-- A count can wait for the keys, as the step never raises. -/
theorem count_mapM (G : Term → Except Exception Term) (l : List Term) :
    ∀ acc, Counts acc →
      count (fun x acc => G x >>= fun key => Freq key acc) l acc = (l.mapM G >>= fun ys => count Freq ys acc) := by
  induction l with
  | nil => intro acc _; rfl
  | cons x rest ih =>
    intro acc hacc
    cases hG : G x with
    | error e => simp only [count, List.mapM_cons, hG]; rfl
    | ok key =>
      obtain ⟨acc', hf, hc⟩ := freq_counts key acc hacc
      have hG' : G x = pure key := hG
      have hf' : Freq key acc = pure acc' := hf
      simp only [count, List.mapM_cons, hG', hf', pure_bind, bind_assoc]
      exact ih acc' hc

/-- `Enum.map/2` on a proper list is `List.mapM` of its function. -/
theorem map_list (d : Dispatcher) (f : Term) (G : Term → Except Exception Term)
    (hG : ∀ x, d.pure f #[x] = G x)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) (l : List Term) :
    Elixir.Enum.«map/2» d (Term.list l) f = (l.mapM G >>= fun ys => pure (Term.list ys)) := by
  have lmap : Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f = (l.mapM G >>= fun ys => pure (Term.list ys)) := by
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
  rw [← lmap]
  unfold Elixir.Enum.«map/2»
  cases l <;> simp [Term.list, Erlang.erlang.«is_list/1», Term.true]

/-- The `by/2` side: a count of what `f` returns. -/
theorem by_count (k m : Nat) (l : List Term) (f : Term) (G : Term → Except Exception Term)
    (hs : ∀ j, k ≤ j → ∀ x, (D j).pure f #[x] = G x) (hk : k ≤ m) :
    «by/2» (D (m + 2)) (Term.list l) f = count (fun x acc => G x >>= fun key => Freq key acc) l (.map []) := by
  unfold «by/2»
  simp only [pure_bind]
  rw [frequencies_by_count (m + 1) l _ ⟨_, _, _, _, rfl⟩]
  simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-by/2-fun-0-/1».pure, «-by/2-fun-0-/2»,
    hs m hk]

/-- Counting what `k` returns with `Map.update/4` is `Enum.frequencies_by/2`. -/
theorem counted_by (k m : Nat) (l : List Term) (f : Term) (G : Term → Except Exception Term)
    (hs : ∀ j, k ≤ j → ∀ x, (D j).pure f #[x] = G x) (hk : k ≤ m) :
    «counted/2» (D (m + 2)) (Term.list l) f = «by/2» (D (m + 2)) (Term.list l) f := by
  rw [by_count k m l f G hs hk]
  unfold «counted/2»
  simp only [pure_bind]
  rw [reduce_count _ _ rfl]
  apply count_congr _ _ _ (fun x acc hacc r h => keyed_counts G x acc hacc r h) l _ counts_empty
  intro x acc hacc
  simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted/2-fun-1-/2».pure, «-counted/2-fun-1-/3»,
    hs (m + 1) (by omega), pure_bind]
  cases G x with
  | error e => rfl
  | ok key =>
    simp only [bind, Except.bind]
    refine update_freq _ _ _ _ (fun v => ?_) rfl hacc
    simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted/2-fun-0-/1».pure, «-counted/2-fun-0-/1»]

/-- The same, adding one by `fn n -> n + 1 end`. -/
theorem counted_fn (k m : Nat) (l : List Term) (f : Term) (G : Term → Except Exception Term)
    (hs : ∀ j, k ≤ j → ∀ x, (D j).pure f #[x] = G x) (hk : k ≤ m) :
    «counted_fn/2» (D (m + 2)) (Term.list l) f = «by/2» (D (m + 2)) (Term.list l) f := by
  rw [by_count k m l f G hs hk]
  unfold «counted_fn/2»
  simp only [pure_bind]
  rw [reduce_count _ _ rfl]
  apply count_congr _ _ _ (fun x acc hacc r h => keyed_counts G x acc hacc r h) l _ counts_empty
  intro x acc hacc
  simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted_fn/2-fun-1-/2».pure, «-counted_fn/2-fun-1-/3»,
    hs (m + 1) (by omega), pure_bind]
  cases G x with
  | error e => rfl
  | ok key =>
    simp only [bind, Except.bind]
    refine update_freq _ _ _ _ (fun v => ?_) rfl hacc
    simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted_fn/2-fun-0-/1».pure, «-counted_fn/2-fun-0-/1»]

/-- Counting each element with `Map.update/4` is `Enum.frequencies/1`. -/
theorem counted_self (m : Nat) (l : List Term) :
    «counted_self/1» (D (m + 1)) (Term.list l) = «frequencies/1» (D (m + 1)) (Term.list l) := by
  unfold «counted_self/1» «frequencies/1»
  simp only [pure_bind]
  rw [reduce_count _ _ rfl, frequencies_count]
  apply count_congr _ _ _ (fun x acc hacc r h => ?_) l _ counts_empty
  · intro x acc hacc
    simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted_self/1-fun-1-/2».pure,
      «-counted_self/1-fun-1-/2», pure_bind]
    refine update_freq _ _ _ _ (fun v => ?_) rfl hacc
    simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-counted_self/1-fun-0-/1».pure,
      «-counted_self/1-fun-0-/1»]
  · obtain ⟨acc', hf, hc⟩ := freq_counts x acc hacc
    rw [hf] at h
    cases h
    exact hc

/-- A count of what `Enum.map/2` returns is a count by its function. -/
theorem counted_mapped (k m : Nat) (l : List Term) (f : Term) (G : Term → Except Exception Term)
    (hs : ∀ j, k ≤ j → ∀ x, (D j).pure f #[x] = G x) (hk : k ≤ m) :
    «mapped/2» (D (m + 2)) (Term.list l) f = «by/2» (D (m + 2)) (Term.list l) f := by
  rw [by_count k m l f G hs hk, count_mapM G l _ counts_empty]
  unfold «mapped/2»
  simp only [pure_bind]
  rw [map_list _ _ G (fun x => by
      simp only [Erlang.program.«Elixir.Burnish.CountedLawsTest:-mapped/2-fun-0-/1».pure, «-mapped/2-fun-0-/2»,
        hs (m + 1) (by omega)]) rfl]
  cases List.mapM G l with
  | error e => rfl
  | ok ys => simp [bind, Except.bind, pure, Except.pure, frequencies_count]

end CountedLaws
