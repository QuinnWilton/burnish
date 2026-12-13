module

public import Elixir.Burnish.FusionLawsTest
public import Erlang.program

@[expose] public section

/-!
`Burnish.Fusion` writes `Enum.map(xs, f) |> Map.new()` and
`Enum.into(Enum.map(xs, f), %{})` as `Map.new(xs, f)`, for an `f` of
one argument. These equations justify it, between the functions Lynx
translates from Elixir's own `Map` and `Enum`, whatever `xs` is and
whatever calling `f` does.

`Enum.map/2` returns a list cell or the empty list (`map_cell`), on
which `Map.new/1` and `Enum.into(_, %{})` are both `:maps.from_list/1`
(`new_cell`, `into_cell`), so the two pipelines are one
(`new_eq_into`). On anything but a map (`fused_not_map`) and on a
struct (`fused_struct`), `Map.new/2` is by definition `Enum.map/2` and
then `:maps.from_list/1`, for any dispatcher.

On a map that is no struct, `Map.new/2` walks the map's iterator, which
Lynx models as the pairs in `:maps.to_list/1` order. `Enum.map/2` folds
over those same pairs and reverses. Both call `f` on each pair in turn
and build the same list (`fused_plain`). The walk is not structural
recursion, so Lynx bounds it by the dispatcher's depth, one level a
pair, while the fold reaches `f` through two of `Enum`'s closures at a
fixed depth. Because `f` is called at different depths on the two
sides, the equation assumes `f`'s calls stop depending on the depth
past some `k` (`hs`) and holds at any depth past `k` and the map's
size. A closure that returns on the BEAM, which has no depth, meets
that.

`Enum.into(_, MapSet.new())` of a list calls `MapSet.new/1` on it
(`set_into`). `MapSet.new/1` calls back into `Enum`, a cycle Lynx
refuses, so it is cut off here and `test/laws/sets` proves the rest.
-/

namespace FusionLaws

open Lynx

/-- A list cell or the empty list, what `is_list/1` accepts. -/
def IsCell : Term → Prop
  | .nil => True
  | .cons _ _ => True
  | _ => False

theorem new_cell (d : Dispatcher) (l : Term) (h : IsCell l) :
    Elixir.Map.«new/1» d l = Erlang.maps.«from_list/1» l := by
  cases l <;> simp_all [IsCell, Elixir.Map.«new/1», Erlang.erlang.«is_list/1»]

theorem into_cell (d : Dispatcher) (l : Term) (h : IsCell l) :
    Elixir.Enum.«into/2» d l (.map []) = Erlang.maps.«from_list/1» l := by
  cases l <;> simp_all [IsCell, Elixir.Enum.«into/2», Elixir.Enum.«into_map/1», Erlang.erlang.«is_list/1»,
    Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Term.getMapKeys, Lynx.Except.andAlso_eq,
    Erlang.erlang.«map_size/1», Erlang.erlang.«==/2», Term.mapLookup]

theorem reverse2_cons (l a b : Term) : ∀ r, Erlang.lists.«reverse/2» l (.cons a b) = .ok r → ∃ c e, r = .cons c e := by
  induction l generalizing a b with
  | nil => intro r h; simp [Erlang.lists.«reverse/2»] at h; exact ⟨_, _, h.symm⟩
  | cons x rest _ ih => intro r h; rw [Erlang.lists.«reverse/2»] at h; exact ih _ _ r h
  | _ => intro r h; simp [Erlang.lists.«reverse/2»] at h

theorem reverse1_cell (x r : Term) (h : Erlang.lists.«reverse/1» x = .ok r) : IsCell r := by
  unfold Erlang.lists.«reverse/1» at h
  split at h
  all_goals first
    | (simp at h; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [IsCell])
    | (obtain ⟨c, e, rfl⟩ := reverse2_cons _ _ _ r (by simpa [Term.list] using h); trivial)

theorem bind_reverse_cell (x : Except Exception Term) (r : Term)
    (h : (x >>= fun l => Erlang.lists.«reverse/1» l) = .ok r) : IsCell r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok l => exact reverse1_cell l r h

theorem lmap_cell (d : Dispatcher) (xs f : Term) : ∀ r, Elixir.Enum.«-map/2-lists^map/1-/2» d xs f = .ok r → IsCell r := by
  intro r h
  rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at h
  split at h
  · simp only [bind, Except.bind] at h
    split at h <;> try simp at h
    split at h <;> simp at h
    subst h; trivial
  · simp only [Lynx.Except.guard, Except.tryWith] at h
    split at h
    · repeat' split at h
      all_goals simp only [pure, Except.pure, Erlang.erlang.«error/2», Except.ok.injEq, reduceCtorEq] at h
      all_goals (subst h; trivial)
    · simp_all [Erlang.erlang.«error/2»]

theorem map_cell (d : Dispatcher) (xs f : Term) : ∀ r, Elixir.Enum.«map/2» d xs f = .ok r → IsCell r := by
  intro r h
  unfold Elixir.Enum.«map/2» at h
  simp only [Lynx.Except.guard] at h
  split at h
  · rename_i hk
    have hm : ∃ es, xs = .map es := by
      cases xs <;> simp_all [Term.getMapKeys]
    obtain ⟨es, rfl⟩ := hm
    simp only [Erlang.erlang.«is_list/1», Except.tryWith] at h
    simp only [Term.false] at h
    repeat' split at h
    all_goals (try simp only [bind, Except.bind, pure, Except.pure] at h)
    all_goals (repeat' split at h)
    all_goals (try simp only [Except.ok.injEq, reduceCtorEq] at h)
    all_goals first | (subst h; trivial) | exact lmap_cell _ _ _ _ h
  · cases xs
    all_goals simp only [Erlang.erlang.«is_list/1», Except.tryWith] at h
    all_goals first
      | exact lmap_cell _ _ _ _ h
      | (simp only [pure_bind] at h; exact bind_reverse_cell _ _ h)

/-- Building a map from what `Enum.map/2` returns, by `Map.new/1`, is
building it by `:maps.from_list/1`. -/
theorem map_then_new (d : Dispatcher) (xs f : Term) :
    (Elixir.Enum.«map/2» d xs f >>= Elixir.Map.«new/1» d) =
      (Elixir.Enum.«map/2» d xs f >>= Erlang.maps.«from_list/1») := by
  cases h : Elixir.Enum.«map/2» d xs f with
  | error e => rfl
  | ok l => exact new_cell d l (map_cell d xs f l h)

theorem map_then_into (d : Dispatcher) (xs f : Term) :
    (Elixir.Enum.«map/2» d xs f >>= fun l => Elixir.Enum.«into/2» d l (.map [])) =
      (Elixir.Enum.«map/2» d xs f >>= Erlang.maps.«from_list/1») := by
  cases h : Elixir.Enum.«map/2» d xs f with
  | error e => rfl
  | ok l => exact into_cell d l (map_cell d xs f l h)

theorem new_from_enum_fused (d : Dispatcher) (xs f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) :
    Elixir.Map.«new_from_enum/2» d xs f = (Elixir.Enum.«map/2» d xs f >>= Erlang.maps.«from_list/1») := by
  unfold Elixir.Map.«new_from_enum/2»
  simp [hf, Term.true]

/-- On anything but a map, `Map.new/2` is `Enum.map/2` and then `Map.new/1`. -/
theorem fused_not_map (d : Dispatcher) (xs f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) (hx : ∀ es, xs ≠ .map es) :
    Elixir.Map.«new/2» d xs f = (Elixir.Enum.«map/2» d xs f >>= Elixir.Map.«new/1» d) := by
  rw [map_then_new, ← new_from_enum_fused d xs f hf]
  unfold Elixir.Map.«new/2»
  cases xs <;> simp_all [Term.getMapKeys]

theorem mapM_head (g : Term → Option Term) (k : Term) (ks : List Term) (v : Term) (vs : List Term)
    (h : ((k :: ks).mapM g).getD [] = v :: vs) : (([k] : List Term).mapM g).getD [] = [v] := by
  simp only [List.mapM_cons, List.mapM_nil] at *
  cases hk : g k with
  | none => simp [hk] at h
  | some w =>
    cases hr : ks.mapM g with
    | none => simp [hk, hr] at h
    | some ws => simp_all [Option.bind]

theorem keys_head (k : Term) (ks : List Term) (m : Term) (v : Term) (vs : List Term)
    (h : Term.getMapKeys (k :: ks) m = v :: vs) : Term.getMapKeys [k] m = [v] := by
  cases m
  all_goals simp only [Term.getMapKeys] at h ⊢
  all_goals first | exact mapM_head _ _ _ _ _ h | simp at h

/-- `Enum.map/2` on a map that is no struct folds it, then reverses. -/
theorem enum_map_plain (d : Dispatcher) (es : List (Term × Term)) (f : Term)
    (hp : ∀ n, Term.getMapKeys [.atom "__struct__"] (.map es) ≠ [.atom n]) :
    Elixir.Enum.«map/2» d (.map es) f =
      (Erlang.maps.«fold/3» d (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
          #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[f]]) .nil (.map es) >>= Erlang.lists.«reverse/1») := by
  unfold Elixir.Enum.«map/2»
  simp only [Lynx.Except.guard, Except.tryWith, Erlang.erlang.«is_list/1», Term.false, pure_bind]
  have h4 : ∀ a b c, Term.getMapKeys [.atom "__struct__", .atom "first", .atom "last", .atom "step"] (.map es) ≠
      [.atom "Elixir.Range", a, b, c] := fun a b c hk => hp _ (keys_head _ _ _ _ _ hk)
  generalize Term.getMapKeys [.atom "__struct__", .atom "first", .atom "last", .atom "step"] (.map es) = k4 at h4 ⊢
  have h1 : ∀ v, Term.getMapKeys [.atom "__struct__"] (.map es) = [v] → Erlang.erlang.«is_atom/1» v = .ok (.atom "false") := by
    intro v hv
    cases v <;> simp_all [Erlang.erlang.«is_atom/1», Term.false]
  generalize hk1 : Term.getMapKeys [.atom "__struct__"] (.map es) = k1 at h1 ⊢
  split
  · simp at *
  split
  · rename_i a b c
    exact absurd rfl (h4 a b c)
  congr 1
  split
  · simp at *
  split
  · exact absurd rfl (h4 _ _ _)
  split
  · rw [h1 _ rfl]
    simp
  · rfl

theorem foldlM_cons {α : Type} (g : α → Except Exception Term) (ps : List α) : ∀ acc : Term,
    ps.foldlM (fun acc p => g p >>= fun y => pure (Term.cons y acc)) acc =
      (ps.mapM g >>= fun ys => pure (ys.foldl (fun a y => Term.cons y a) acc)) := by
  induction ps with
  | nil => intro acc; rfl
  | cons p rest ih =>
    intro acc
    simp only [List.foldlM_cons, List.mapM_cons]
    cases g p with
    | error e => rfl
    | ok y =>
      simp only [bind, Except.bind, pure, Except.pure] at ih ⊢
      rw [ih]
      cases List.mapM g rest <;> rfl

theorem foldl_cons_list (ys zs : List Term) :
    ys.foldl (fun a y => Term.cons y a) (Term.list zs) = Term.list (ys.reverse ++ zs) := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]; exact ih (y :: zs)

theorem reverse1_list (l : List Term) : Erlang.lists.«reverse/1» (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    simp only [Term.list, Erlang.lists.«reverse/1»]
    have := Erlang.lists.«reverse/2_list» (c :: rest) (Term.list [b, a])
    simp only [Term.list] at this
    rw [this, foldl_cons_list (c :: rest) [b, a]]
    simp

/-- Each binding of the map in turn, as a `{key, value}` pair. -/
abbrev pairs (es : List (Term × Term)) : List Term := (Term.mapEntries es).map fun e => .tuple #[e.1, e.2]

theorem do_map_list (f : Term) (k : Nat) (G : Term → Except Exception Term)
    (hs : ∀ m, k ≤ m → ∀ x, (Dispatcher.ofTable Erlang.program.fun_table m).pure f #[x] = G x)
    (ps : List Term) (hps : ∀ p ∈ ps, ∃ a b, p = .tuple #[a, b]) : ∀ m, k + ps.length < m →
      (Erlang.maps.«next/1» (Term.list ps) >>= fun it =>
          Elixir.Map.«do_map/2» (Dispatcher.ofTable Erlang.program.fun_table m) it f) =
        (ps.mapM G >>= fun ys => pure (Term.list ys)) := by
  induction ps with
  | nil =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [Erlang.maps.«next/1», Term.list, Elixir.Map.«do_map/2», Dispatcher.ofTable, Dispatcher.step]
  | cons p rest ih =>
    intro m hm
    obtain ⟨a, b, rfl⟩ := hps p (by simp)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hrest := ih (fun q hq => hps q (by simp [hq])) m' (by simp at hm; omega)
    simp only [Erlang.maps.«next/1», Except.ok_bind]
    rw [Elixir.Map.«do_map/2».eq_def]
    simp only [Dispatcher.ofTable, Dispatcher.step]
    rw [hs m' (by simp at hm; omega), List.mapM_cons]
    cases G (Term.tuple #[a, b]) with
    | error e => rfl
    | ok y =>
      have h2 := congrArg (· >>= fun t => (pure (Term.cons y t) : Except Exception Term)) hrest
      simp only [bind_assoc, pure_bind] at h2
      simpa [Term.list, bind_assoc, pure_bind] using h2

theorem mapM_pairs (G : Term → Except Exception Term) (es : List (Term × Term)) :
    (pairs es).mapM G = (Term.mapEntries es).mapM fun e => G (.tuple #[e.1, e.2]) := by
  unfold pairs
  generalize Term.mapEntries es = l
  induction l with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, List.mapM_cons, ih]

theorem new_from_map_eq (d : Dispatcher) (es : List (Term × Term)) (f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) :
    Elixir.Map.«new_from_map/2» d (.map es) f =
      ((Erlang.maps.«next/1» (Term.list (pairs es)) >>= fun it => Elixir.Map.«do_map/2» d it f) >>=
        Erlang.maps.«from_list/1») := by
  unfold Elixir.Map.«new_from_map/2»
  simp [hf, Term.true, Erlang.maps.«iterator/1», pairs, bind_assoc]

theorem map_new_plain (d : Dispatcher) (es : List (Term × Term)) (f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (hp : ∀ n, Term.getMapKeys [.atom "__struct__"] (.map es) ≠ [.atom n]) :
    Elixir.Map.«new/2» d (.map es) f =
      ((Erlang.maps.«next/1» (Term.list (pairs es)) >>= fun it => Elixir.Map.«do_map/2» d it f) >>=
        Erlang.maps.«from_list/1») := by
  have h1 : ∀ v, Term.getMapKeys [.atom "__struct__"] (.map es) = [v] → Erlang.erlang.«is_atom/1» v = .ok (.atom "false") := by
    intro v hv
    cases v <;> simp_all [Erlang.erlang.«is_atom/1», Term.false]
  unfold Elixir.Map.«new/2»
  simp only [Lynx.Except.guard, Except.tryWith]
  generalize hk1 : Term.getMapKeys [.atom "__struct__"] (.map es) = k1 at h1 ⊢
  have hm := new_from_map_eq d es f hf
  split
  · rw [h1 _ rfl]
    exact hm
  · exact hm

theorem fold_plain (n : Nat) (es : List (Term × Term)) (f : Term) :
    Erlang.maps.«fold/3» (Dispatcher.ofTable Erlang.program.fun_table (n + 2))
        (.function false "Elixir.Enum" "-map/2-anonymous-3-" 3
          #[.function false "Elixir.Enum" "-map/2-fun-0-" 2 #[f]]) .nil (.map es) =
      (Term.mapEntries es).foldlM (fun acc e =>
        (Dispatcher.ofTable Erlang.program.fun_table n).pure f #[.tuple #[e.1, e.2]] >>= fun y =>
          pure (Term.cons y acc)) .nil := by
  unfold Erlang.maps.«fold/3»
  simp only [dispatch_except]
  congr

/-- On a map that is no struct, `Map.new/2` is `Enum.map/2` and then
`Map.new/1`, for a function whose calls no longer depend on the depth
past `k`, at any depth past `k` and the map's size. -/
theorem fused_plain (k n : Nat) (es : List (Term × Term)) (f : Term) (G : Term → Except Exception Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (hp : ∀ n, Term.getMapKeys [.atom "__struct__"] (.map es) ≠ [.atom n])
    (hs : ∀ m, k ≤ m → ∀ x, (Dispatcher.ofTable Erlang.program.fun_table m).pure f #[x] = G x)
    (hn : k + (Term.mapEntries es).length + 2 ≤ n) :
    Elixir.Map.«new/2» (Dispatcher.ofTable Erlang.program.fun_table n) (.map es) f =
      (Elixir.Enum.«map/2» (Dispatcher.ofTable Erlang.program.fun_table n) (.map es) f >>=
        Elixir.Map.«new/1» (Dispatcher.ofTable Erlang.program.fun_table n)) := by
  rw [map_then_new, enum_map_plain _ _ _ hp, map_new_plain _ _ _ hf hp]
  have htup : ∀ p ∈ pairs es, ∃ a b, p = .tuple #[a, b] := by
    intro p hp; simp only [pairs, List.mem_map] at hp; obtain ⟨e, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  rw [do_map_list f k G hs (pairs es) htup n (by simp [pairs]; omega)]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  rw [fold_plain]
  have hg : ∀ e : Term × Term, (Dispatcher.ofTable Erlang.program.fun_table n').pure f #[.tuple #[e.1, e.2]] =
      G (.tuple #[e.1, e.2]) := fun e => hs n' (by omega) _
  simp only [hg]
  have hfold := foldlM_cons (fun e : Term × Term => G (.tuple #[e.1, e.2])) (Term.mapEntries es) .nil
  rw [hfold, mapM_pairs]
  cases (Term.mapEntries es).mapM fun e => G (.tuple #[e.1, e.2]) with
  | error e => rfl
  | ok ys =>
    simp only [bind, Except.bind, pure, Except.pure]
    rw [show (Term.nil : Term) = Term.list [] from rfl, foldl_cons_list, reverse1_list]
    simp

/-- On a struct, `Map.new/2` is `Enum.map/2` and then `Map.new/1`. -/
theorem fused_struct (d : Dispatcher) (es : List (Term × Term)) (n : String) (f : Term)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (hs : Term.getMapKeys [.atom "__struct__"] (.map es) = [.atom n]) :
    Elixir.Map.«new/2» d (.map es) f = (Elixir.Enum.«map/2» d (.map es) f >>= Elixir.Map.«new/1» d) := by
  rw [map_then_new, ← new_from_enum_fused d _ f hf]
  unfold Elixir.Map.«new/2»
  simp [hs, Erlang.erlang.«is_atom/1», Term.true]

/-- The two pipelines `Burnish.Fusion` fuses are one. -/
theorem new_eq_into (d : Dispatcher) (xs f : Term) :
    (Elixir.Enum.«map/2» d xs f >>= Elixir.Map.«new/1» d) =
      (Elixir.Enum.«map/2» d xs f >>= fun l => Elixir.Enum.«into/2» d l (.map [])) := by
  rw [map_then_new, map_then_into]

/-- `MapSet.new()`, which the compiler writes as the struct itself. -/
abbrev emptySet : Term :=
  .map [(.atom "__struct__", .atom "Elixir.MapSet"), (.atom "map", .map [])]

/-- `Enum.into(_, MapSet.new())` calls `MapSet.new/1` on what `Enum.map/2`
returns. `MapSet.new/1` is cut off here and closes only as the same call
on both sides; `test/laws/sets` proves what it does. -/
theorem set_into (d : Dispatcher) (xs f : Term) :
    (Elixir.Enum.«map/2» d xs f >>= fun l => Elixir.Enum.«into/2» d l emptySet) =
      (Elixir.Enum.«map/2» d xs f >>= Elixir.MapSet.«new/1») := by
  cases h : Elixir.Enum.«map/2» d xs f with
  | error e => rfl
  | ok l =>
    have hc := map_cell d xs f l h
    cases l <;> simp_all [IsCell, Elixir.Enum.«into/2», Elixir.MapSet.«size/1», Erlang.sets.«size/1»,
      Lynx.Except.andAlso_eq, Erlang.erlang.«is_map/1», Erlang.erlang.«is_map_key/2»,
      Erlang.erlang.«map_get/2», Term.getMapKeys, Erlang.erlang.«==/2», Term.mapLookup]

/-- `Map.get/3` is the `case` on `Map.fetch/2` that gives the value
found, or the default where the key is missing; on anything but a map
both raise `{:badmap, m}`. -/
theorem get_fetch (m k dflt : Term) :
    Elixir.Map.«get/3» m k dflt = Elixir.Burnish.FusionLawsTest.«fetched/3» m k dflt := by
  unfold Elixir.Map.«get/3» Elixir.Burnish.FusionLawsTest.«fetched/3»
  cases m with
  | map e =>
    simp only [Term.getMapKeys_single]
    cases h : Term.mapLookup e k <;>
      simp [Erlang.maps.«find/2», h, bind, Except.bind, pure, Except.pure]
  | _ => simp [Term.getMapKeys, Erlang.maps.«find/2», Erlang.erlang.«error/2», bind, Except.bind]

end FusionLaws
