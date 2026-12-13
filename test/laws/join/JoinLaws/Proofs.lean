module

public import Elixir.Burnish.JoinLawsTest
public import Erlang.program

@[expose] public section

/-!
Under the `:raises` relation, `Burnish.Fusion` writes
`Enum.join(Enum.map(xs, f), joiner)` as `Enum.map_join(xs, joiner, f)`,
for a literal string `joiner` and an `f` of one argument. The two are
not equal: the pipeline calls `f` on every element before it turns any
result into a string, and `Enum.map_join/3` turns each result into a
string as `f` returns it, so when both fail they may fail differently.
What holds is `Same`: whenever either returns a value, the other returns
that value too (`mapM_fuse` is the heart of it).

This is proved from `Enum`'s own code for anything `is_list/1` accepts,
proper or not (`joined_list`), and for a map that is no struct
(`joined_map`), whose pairs both functions fold over in the order
`:maps.to_list/1` gives. Both call `f` through closures `Enum` builds,
at different depths of the dispatcher, so the relation is stated for an
`f` whose calls stop depending on the depth past some `k`, at a depth a
little past `k`: every closure that returns on the BEAM, which has no
depth, is such an `f`. A range, a struct and any other enumerable go
through code the laws do not cover: `Enum`'s recursions over a range,
which Lynx bounds by the depth, and the `Enumerable` protocol, which
this group cuts off.
-/

namespace JoinLaws
open Lynx

/-- Two runs return the same value whenever either returns one, and so
raise together, perhaps not the same exception. -/
def Same (a b : Except Exception Term) : Prop := ∀ v, a = .ok v ↔ b = .ok v

theorem Same.refl (a : Except Exception Term) : Same a a := fun _ => Iff.rfl

theorem Same.of_eq {a b : Except Exception Term} (h : a = b) : Same a b := h ▸ Same.refl a

theorem Same.trans {a b c : Except Exception Term} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  fun v => (h1 v).trans (h2 v)

theorem Same.symm {a b : Except Exception Term} (h : Same a b) : Same b a := fun v => (h v).symm

theorem Same.bind {a b : Except Exception Term} {k k' : Term → Except Exception Term}
    (h : Same a b) (hk : ∀ x, Same (k x) (k' x)) : Same (a >>= k) (b >>= k') := by
  cases ha : a with
  | ok x =>
    have hb : b = .ok x := (h x).mp ha
    subst hb
    simpa [bind, Except.bind] using hk x
  | error e =>
    cases hb : b with
    | ok y => have := (h y).mpr hb; rw [ha] at this; cases this
    | error e' => intro v; simp [bind, Except.bind]

/-- A run that never returns is `Same` as any other that never returns. -/
theorem Same.of_fails {a b : Except Exception Term} (ha : ∀ v, a ≠ .ok v) (hb : ∀ v, b ≠ .ok v) :
    Same a b := fun v => ⟨fun h => absurd h (ha v), fun h => absurd h (hb v)⟩

/-- A list cell or the empty list, what `is_list/1` accepts. -/
def IsCell : Term → Prop
  | .nil => True
  | .cons _ _ => True
  | _ => False

theorem lmap_list (d : Dispatcher) (f : Term) (G : Term → Except Exception Term)
    (hG : ∀ x, d.pure f #[x] = G x)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true) (l : List Term) :
    Elixir.Enum.«-map/2-lists^map/1-/2» d (Term.list l) f = (l.mapM G >>= fun ys => pure (Term.list ys)) := by
  induction l with
  | nil =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp [Term.list, Lynx.Except.guard, hf, Term.true]
  | cons x rest ih =>
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
    simp only [Term.list, List.mapM_cons, hG] at ih ⊢
    rw [ih]
    cases G x with
    | error e => rfl
    | ok y => cases List.mapM G rest <;> rfl

/-- A list cell that is no proper list: some tail is neither a cell nor `[]`. -/
theorem lmap_improper (d : Dispatcher) (f : Term) (xs : Term) (hx : ∀ l, xs ≠ Term.list l) :
    ∀ v, Elixir.Enum.«-map/2-lists^map/1-/2» d xs f ≠ .ok v := by
  induction xs with
  | nil => exact absurd rfl (hx [])
  | cons x rest _ ih =>
    have hr : ∀ l, rest ≠ Term.list l := fun l h => hx (x :: l) (by simp [Term.list, h])
    intro v h
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at h
    simp only [bind, Except.bind] at h
    split at h <;> try simp at h
    split at h
    · simp at h
    · rename_i t ht; exact ih hr t ht
  | _ =>
    intro v h
    rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def] at h
    simp [Erlang.erlang.«error/2»] at h

theorem map2_cell (d : Dispatcher) (xs f : Term) (hx : IsCell xs) :
    Elixir.Enum.«map/2» d xs f = Elixir.Enum.«-map/2-lists^map/1-/2» d xs f := by
  unfold Elixir.Enum.«map/2»
  cases xs <;> simp_all [IsCell, Lynx.Except.guard, Erlang.erlang.«is_list/1», Term.true]

/-- The joiner between each two elements. -/
def interL (j : Term) : List Term → List Term
  | [] => []
  | [z] => [z]
  | z :: rest => z :: j :: interL j rest

theorem mi_list (d : Dispatcher) (j c : Term) (C : Term → Except Exception Term)
    (hC : ∀ x, d.pure c #[x] = C x) (l : List Term) :
    Elixir.Enum.«map_intersperse_list/3» d (Term.list l) j c =
      (l.mapM C >>= fun zs => pure (Term.list (interL j zs))) := by
  induction l with
  | nil => rw [Elixir.Enum.«map_intersperse_list/3».eq_def]; rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      rw [Elixir.Enum.«map_intersperse_list/3».eq_def]
      simp only [Term.list, hC, List.mapM_cons, List.mapM_nil]
      cases C x <;> rfl
    | cons y r =>
      rw [Elixir.Enum.«map_intersperse_list/3».eq_def]
      simp only [Term.list, hC, List.mapM_cons] at ih ⊢
      rw [ih]
      cases C x with
      | error e => rfl
      | ok z =>
        cases C y with
        | error e => rfl
        | ok w => cases List.mapM C r <;> rfl

theorem mi_improper (d : Dispatcher) (j c : Term) (xs : Term) (hx : ∀ l, xs ≠ Term.list l) :
    ∀ v, Elixir.Enum.«map_intersperse_list/3» d xs j c ≠ .ok v := by
  induction xs with
  | nil => exact absurd rfl (hx [])
  | cons x rest _ ih =>
    have hr : ∀ l, rest ≠ Term.list l := fun l h => hx (x :: l) (by simp [Term.list, h])
    have hn : rest ≠ .nil := fun h => hr [] (by simp [Term.list, h])
    intro v h
    rw [Elixir.Enum.«map_intersperse_list/3».eq_def] at h
    split at h
    · simp at *
    · simp_all
    · rename_i x' rest' _ heq
      simp only [Term.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [bind, Except.bind] at h
      split at h <;> try simp at h
      split at h
      · simp at h
      · rename_i t ht; exact ih hr t ht
    · simp at *
  | _ =>
    intro v h
    rw [Elixir.Enum.«map_intersperse_list/3».eq_def] at h
    simp at h

abbrev e2s := Elixir.Enum.«entry_to_string/1»

theorem closure_pure (m : Nat) (f x : Term) :
    (Dispatcher.ofTable Erlang.program.fun_table (m + 1)).pure
        (.function false "Elixir.Enum" "-map_join/3-fun-0-" 1 #[f]) #[x] =
      ((Dispatcher.ofTable Erlang.program.fun_table m).pure f #[x] >>= e2s) := by
  rw [Erlang.program.«Elixir.Enum:-map_join/3-fun-0-/1».pure]
  unfold Elixir.Enum.«-map_join/3-fun-0-/2»
  rfl

theorem intersperse_cell (d : Dispatcher) (xs j c : Term) (hx : IsCell xs) :
    Elixir.Enum.«map_intersperse/3» d xs j c = Elixir.Enum.«map_intersperse_list/3» d xs j c := by
  unfold Elixir.Enum.«map_intersperse/3»
  cases xs <;> simp_all [IsCell, Lynx.Except.guard, Erlang.erlang.«is_list/1», Term.true]

theorem map_join_eq (d : Dispatcher) (xs f : Term) (b : ByteArray) (h : Term.Bitstring.Valid b 0) :
    Elixir.Enum.«map_join/3» d xs (.bitstring b 0 h) f =
      (Elixir.Enum.«map_intersperse/3» d xs (.bitstring b 0 h)
          (.function false "Elixir.Enum" "-map_join/3-fun-0-" 1 #[f]) >>=
        Erlang.erlang.«iolist_to_binary/1») := by
  unfold Elixir.Enum.«map_join/3»
  simp

theorem e2s_list (n : Nat) (ys : List Term) :
    Elixir.Enum.«map/2» (Dispatcher.ofTable Erlang.program.fun_table n) (Term.list ys)
        (.function false "Elixir.Enum" "entry_to_string" 1 #[]) =
      (ys.mapM e2s >>= fun zs => pure (Term.list zs)) := by
  rw [map2_cell _ _ _ (by cases ys <;> trivial)]
  exact lmap_list _ _ e2s (fun x => Erlang.program.«Elixir.Enum:entry_to_string/1».pure n x)
    (by simp [Erlang.erlang.«is_function/2»]) ys

theorem reverse1_list (l : List Term) :
    Erlang.lists.«reverse/1» (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | a :: b :: c :: rest =>
    simp only [Term.list, Erlang.lists.«reverse/1»]
    have := Erlang.lists.«reverse/2_lists» (c :: rest) [b, a]
    simp only [Term.list] at this
    rw [this]
    simp

theorem jnel_one (j y acc : Term) :
    Elixir.Enum.«join_non_empty_list/3» (.cons y .nil) j acc = (e2s y >>= fun z => pure (Term.cons z acc)) := by
  rw [Elixir.Enum.«join_non_empty_list/3».eq_def]; rfl

theorem jnel_more (j y y2 r acc : Term) :
    Elixir.Enum.«join_non_empty_list/3» (.cons y (.cons y2 r)) j acc =
      (e2s y >>= fun z => Elixir.Enum.«join_non_empty_list/3» (.cons y2 r) j (.cons j (.cons z acc))) := by
  rw [Elixir.Enum.«join_non_empty_list/3».eq_def]; rfl

theorem jnel_list (j : Term) (r : List Term) : ∀ (y : Term) (acc : List Term),
    Elixir.Enum.«join_non_empty_list/3» (Term.list (y :: r)) j (Term.list acc) =
      ((y :: r).mapM e2s >>= fun zs => pure (Term.list ((interL j zs).reverse ++ acc))) := by
  induction r with
  | nil =>
    intro y acc
    simp only [Term.list, jnel_one, List.mapM_cons, List.mapM_nil]
    cases e2s y <;> rfl
  | cons y2 r2 ih =>
    intro y acc
    simp only [Term.list] at ih ⊢
    rw [jnel_more]
    cases h : e2s y with
    | error e => simp [h, List.mapM_cons, bind, Except.bind]
    | ok z =>
      simp only [bind, Except.bind]
      have := ih y2 (j :: z :: acc)
      simp only [Term.list] at this
      rw [this]
      simp only [List.mapM_cons, h]
      cases e2s y2 with
      | error e => rfl
      | ok w =>
        simp only [bind, Except.bind]
        cases List.mapM e2s r2 with
        | error e => rfl
        | ok ws => simp [pure, Except.pure, interL]

theorem join_list_list (j : Term) (ys : List Term) :
    Elixir.Enum.«join_list/2» (Term.list ys) j =
      (ys.mapM e2s >>= fun zs => Erlang.erlang.«iolist_to_binary/1» (Term.list (interL j zs))) := by
  cases ys with
  | nil => simp [Elixir.Enum.«join_list/2», Term.list, interL, Erlang.erlang.iolist_to_binary_nil]
  | cons y r =>
    rw [Elixir.Enum.«join_list/2».eq_def]
    simp only [Term.list]
    have := jnel_list j r y []
    simp only [Term.list] at this
    rw [this]
    cases List.mapM e2s (y :: r) with
    | error e => rfl
    | ok zs =>
      simp only [bind, Except.bind, pure, Except.pure, List.append_nil]
      rw [reverse1_list]
      simp

/-- The empty string, the joiner `Enum.map_join/2` and `Enum.join/1` use. -/
abbrev empty : Term := .bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)

theorem join2_empty (d : Dispatcher) (l : Term) :
    Elixir.Enum.«join/2» d l empty =
      (Elixir.Enum.«map/2» d l (.function false "Elixir.Enum" "entry_to_string" 1 #[]) >>=
        Erlang.erlang.«iolist_to_binary/1») := by
  unfold Elixir.Enum.«join/2»; rfl

theorem join2_cell (d : Dispatcher) (l : Term) (b : ByteArray) (h : Term.Bitstring.Valid b 0)
    (hb : b.data.toList ≠ []) (hl : IsCell l) :
    Elixir.Enum.«join/2» d l (.bitstring b 0 h) = Elixir.Enum.«join_list/2» l (.bitstring b 0 h) := by
  obtain ⟨⟨bl⟩⟩ := b
  cases bl with
  | nil => exact absurd rfl hb
  | cons c cs =>
    unfold Elixir.Enum.«join/2»
    cases l <;> simp_all [IsCell, Lynx.Except.guard, Lynx.Except.andAlso, Erlang.erlang.«is_list/1»,
      Erlang.erlang.«is_binary/1», Term.true]

theorem empty_append (b : ByteArray) : (⟨#[]⟩ : ByteArray) ++ b = b := ByteArray.empty_append

theorem iolist_inter_empty (zs : List Term) :
    Erlang.erlang.«iolist_to_binary/1» (Term.list (interL empty zs)) =
      Erlang.erlang.«iolist_to_binary/1» (Term.list zs) := by
  suffices h : Lynx.Conversions.iodataBytes (Term.list (interL empty zs)) =
      Lynx.Conversions.iodataBytes (Term.list zs) by
    simp [Erlang.erlang.«iolist_to_binary/1», h]
  induction zs using interL.induct with
  | case1 => rfl
  | case2 z => rfl
  | case3 z rest hr ih =>
    rw [interL.eq_3 _ _ _ hr]
    have he : Lynx.Conversions.iodataBytes (.cons empty (Term.list (interL empty rest))) =
        Lynx.Conversions.iodataBytes (Term.list rest) := by
      rw [← ih]
      conv => lhs; unfold Lynx.Conversions.iodataBytes
      simp only [Lynx.Conversions.iodataBytes, empty]
      cases Lynx.Conversions.iodataBytes (Term.list (interL empty rest)) <;> simp; exact ByteArray.empty_append
    simp only [Term.list] at he ⊢
    conv => lhs; unfold Lynx.Conversions.iodataBytes
    conv => rhs; unfold Lynx.Conversions.iodataBytes
    rw [he]

/-- `Enum.join/2` of a list, by any binary joiner: each element as a
string, the joiner between each two. -/
theorem join2_list (n : Nat) (ys : List Term) (b : ByteArray) (h : Term.Bitstring.Valid b 0) :
    Elixir.Enum.«join/2» (Dispatcher.ofTable Erlang.program.fun_table n) (Term.list ys) (.bitstring b 0 h) =
      (ys.mapM e2s >>= fun zs => Erlang.erlang.«iolist_to_binary/1» (Term.list (interL (.bitstring b 0 h) zs))) := by
  obtain ⟨⟨bl⟩⟩ := b
  cases bl with
  | nil =>
    have : (Term.bitstring ⟨#[]⟩ 0 h) = empty := rfl
    rw [this, join2_empty, e2s_list]
    simp only [bind_assoc, pure_bind, iolist_inter_empty]
  | cons c cs =>
    rw [join2_cell _ _ _ _ (by simp) (by cases ys <;> trivial), join_list_list]

theorem bind_fails {α : Type} {a : Except Exception α} {k : α → Except Exception Term}
    (hk : ∀ x v, k x ≠ .ok v) : ∀ v, (a >>= k) ≠ .ok v := by
  intro v h
  cases a with
  | error e => simp [bind, Except.bind] at h
  | ok x => exact hk x v h

/-- Mapping `G` and then `E` over a list, and mapping `G` then `E` on
each element in turn, return the same whenever either returns: only
which failure comes first differs. -/
theorem mapM_fuse (G E : Term → Except Exception Term) (l : List Term) :
    ∀ K : List Term → Except Exception Term,
      Same (l.mapM G >>= fun ys => ys.mapM E >>= K) (l.mapM (fun x => G x >>= E) >>= K) := by
  induction l with
  | nil => intro K; exact Same.refl _
  | cons x r ih =>
    intro K
    simp only [List.mapM_cons]
    cases hg : G x with
    | error e => exact Same.refl _
    | ok y =>
      cases he : E y with
      | error e =>
        apply Same.of_fails
        · simp only [bind_assoc, Except.ok_bind]
          refine bind_fails (k := fun x => pure (y :: x) >>= fun ys => List.mapM E ys >>= K) fun ys v => ?_
          simp [List.mapM_cons, he, bind, Except.bind, pure, Except.pure]
        · simp [bind, Except.bind, he]
      | ok z =>
        have := ih (fun zs => K (z :: zs))
        simp only [bind_assoc, Except.ok_bind, he, pure_bind] at this ⊢
        simpa [List.mapM_cons, he, bind_assoc] using this

theorem fails_bind {α : Type} {a : Except Exception α} {k : α → Except Exception Term}
    (ha : ∀ x, a ≠ .ok x) : ∀ v, (a >>= k) ≠ .ok v := by
  intro v h
  cases a with
  | error e => simp [bind, Except.bind] at h
  | ok x => exact ha x rfl

/-- On anything `is_list/1` accepts, `Enum.map_join/3` returns what
`Enum.map/2` and then `Enum.join/2` return, whenever either returns, for
a function whose calls no longer depend on the depth past `k`, at any
depth past `k`. -/
theorem joined_list (k n : Nat) (xs f : Term) (b : ByteArray) (h : Term.Bitstring.Valid b 0)
    (G : Term → Except Exception Term) (hx : IsCell xs)
    (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (hs : ∀ m, k ≤ m → ∀ x, (Dispatcher.ofTable Erlang.program.fun_table m).pure f #[x] = G x)
    (hn : k < n) :
    Same (Elixir.Enum.«map_join/3» (Dispatcher.ofTable Erlang.program.fun_table n) xs (.bitstring b 0 h) f)
      (Elixir.Enum.«map/2» (Dispatcher.ofTable Erlang.program.fun_table n) xs f >>= fun l =>
        Elixir.Enum.«join/2» (Dispatcher.ofTable Erlang.program.fun_table n) l (.bitstring b 0 h)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_join_eq, intersperse_cell _ _ _ _ hx, map2_cell _ _ _ hx]
  by_cases hp : ∃ l, xs = Term.list l
  · obtain ⟨l, rfl⟩ := hp
    rw [mi_list _ _ _ (fun x => G x >>= e2s) (fun x => by rw [closure_pure, hs m (by omega)]) l,
      lmap_list _ f G (hs (m + 1) (by omega)) hf l]
    simp only [bind_assoc, pure_bind, join2_list]
    exact (mapM_fuse G e2s l _).symm
  · have hi : ∀ l, xs ≠ Term.list l := fun l he => hp ⟨l, he⟩
    exact Same.of_fails (fails_bind (mi_improper _ _ _ _ hi)) (fails_bind (lmap_improper _ _ _ hi))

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

/-- Each binding of the map in turn, as a `{key, value}` pair. -/
abbrev pairs (es : List (Term × Term)) : List Term := (Term.mapEntries es).map fun e => .tuple #[e.1, e.2]

theorem mapM_pairs (G : Term → Except Exception Term) (es : List (Term × Term)) :
    (pairs es).mapM G = (Term.mapEntries es).mapM fun e => G (.tuple #[e.1, e.2]) := by
  unfold pairs
  generalize Term.mapEntries es = l
  induction l with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons, List.mapM_cons, ih]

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

/-- What `map_intersperse/3` does with what its fold returns: `:first`
for an empty map, else the list built backwards. -/
def finish (r : Term) : Except Exception Term :=
  Erlang.erlang.«==/2» r (.atom "first") >>= fun b =>
    match b with
    | .atom "false" => Erlang.lists.«reverse/1» r
    | .atom "true" => pure .nil
    | other => .error (.error (.tuple #[.atom "case_clause", other]))

theorem intersperse_plain (d : Dispatcher) (es : List (Term × Term)) (j c : Term)
    (hp : ∀ n, Term.getMapKeys [.atom "__struct__"] (.map es) ≠ [.atom n]) :
    Elixir.Enum.«map_intersperse/3» d (.map es) j c =
      (Erlang.maps.«fold/3» d (.function false "Elixir.Enum" "-map_intersperse/3-anonymous-2-" 3
          #[.function false "Elixir.Enum" "-map_intersperse/3-fun-0-" 2 #[c, j]]) (.atom "first") (.map es) >>=
        finish) := by
  unfold Elixir.Enum.«map_intersperse/3»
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
  unfold finish
  congr 1
  split
  · simp at *
  split
  · exact absurd rfl (h4 _ _ _)
  split
  · rw [h1 _ rfl]; rfl
  · rfl

/-- One step of `map_intersperse/3`'s fold: the first element alone, each
later one before the joiner and what came before. -/
def step (j acc : Term) (c : Except Exception Term) : Except Exception Term :=
  match acc with
  | .atom "first" => c >>= fun z => pure (Term.list [z])
  | acc => c >>= fun z => pure (.cons z (.cons j acc))

abbrev mj (f : Term) : Term := .function false "Elixir.Enum" "-map_join/3-fun-0-" 1 #[f]

theorem fold_intersperse (n : Nat) (es : List (Term × Term)) (f j : Term) :
    Erlang.maps.«fold/3» (Dispatcher.ofTable Erlang.program.fun_table (n + 3))
        (.function false "Elixir.Enum" "-map_intersperse/3-anonymous-2-" 3
          #[.function false "Elixir.Enum" "-map_intersperse/3-fun-0-" 2 #[mj f, j]]) (.atom "first") (.map es) =
      (Term.mapEntries es).foldlM (fun acc e =>
        step j acc ((Dispatcher.ofTable Erlang.program.fun_table n).pure f #[.tuple #[e.1, e.2]] >>= e2s))
        (.atom "first") := by
  unfold Erlang.maps.«fold/3»
  simp only [dispatch_except]
  congr

theorem interL_snoc (j c : Term) (pre : List Term) (hp : pre ≠ []) :
    interL j (pre ++ [c]) = interL j pre ++ [j, c] := by
  induction pre using interL.induct with
  | case1 => exact absurd rfl hp
  | case2 z => rfl
  | case3 z rest hr ih =>
    have hc : rest ++ [c] ≠ [] := by simp
    rw [List.cons_append, interL.eq_3 _ _ _ hc, interL.eq_3 _ _ _ hr, ih hr]
    rfl

theorem step_cons (j a t : Term) (c : Except Exception Term) :
    step j (.cons a t) c = (c >>= fun z => pure (.cons z (.cons j (.cons a t)))) := rfl

theorem foldlM_step {α : Type} (C : α → Except Exception Term) (j : Term) (ps : List α) :
    ∀ pre : List Term, pre ≠ [] →
      ps.foldlM (fun acc e => step j acc (C e)) (Term.list (interL j pre).reverse) =
        (ps.mapM C >>= fun cs => pure (Term.list (interL j (pre ++ cs)).reverse)) := by
  induction ps with
  | nil => intro pre _; simp
  | cons e rest ih =>
    intro pre hp
    have hcell : ∃ a t, Term.list (interL j pre).reverse = .cons a t := by
      cases pre with
      | nil => exact absurd rfl hp
      | cons z r =>
        cases r with
        | nil => exact ⟨z, .nil, rfl⟩
        | cons y r' =>
          rw [interL.eq_3 _ _ _ (by simp)]
          simp only [List.reverse_cons, List.append_assoc]
          generalize (interL j (y :: r')).reverse = t
          cases t <;> exact ⟨_, _, rfl⟩
    obtain ⟨a, t, ht⟩ := hcell
    rw [List.foldlM_cons, List.mapM_cons, ht, step_cons, ← ht]
    cases C e with
    | error err => rfl
    | ok z =>
      simp only [bind, Except.bind, pure, Except.pure]
      have := ih (pre ++ [z]) (by simp)
      rw [interL_snoc j z pre hp] at this
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.singleton_append] at this
      simp only [Term.list] at this ⊢
      rw [this]
      cases List.mapM C rest <;> simp [List.append_assoc]

theorem step_first (j : Term) (c : Except Exception Term) :
    step j (.atom "first") c = (c >>= fun z => pure (Term.list [z])) := rfl

theorem finish_list (r : List Term) (hr : r ≠ []) : finish (Term.list r) = .ok (Term.list r.reverse) := by
  cases r with
  | nil => exact absurd rfl hr
  | cons a t =>
    unfold finish
    have : Erlang.erlang.«==/2» (Term.list (a :: t)) (.atom "first") = .ok (.atom "false") := by
      simp [Erlang.erlang.«==/2», Term.list]
    rw [this]
    simp only [Except.ok_bind]
    exact reverse1_list _

theorem fold_first {α : Type} (C : α → Except Exception Term) (j : Term) (ps : List α) :
    (ps.foldlM (fun acc e => step j acc (C e)) (.atom "first") >>= finish) =
      (ps.mapM C >>= fun cs => pure (Term.list (interL j cs))) := by
  cases ps with
  | nil => simp [finish, Erlang.erlang.«==/2», interL, Term.list]
  | cons e rest =>
    rw [List.foldlM_cons, List.mapM_cons, step_first]
    cases C e with
    | error err => rfl
    | ok z =>
      simp only [Except.ok_bind, bind_assoc, pure_bind]
      have := foldlM_step C j rest [z] (by simp)
      simp only [interL, List.reverse_cons, List.reverse_nil, List.nil_append] at this
      simp only [Term.list] at this ⊢
      rw [this]
      cases List.mapM C rest with
      | error err => rfl
      | ok cs =>
        simp only [Except.ok_bind, bind, Except.bind, pure, Except.pure, List.singleton_append]
        have hne : (interL j (z :: cs)).reverse ≠ [] := by
          cases cs with
          | nil => simp [interL]
          | cons y r => rw [interL.eq_3 _ _ _ (by simp)]; simp
        rw [finish_list _ hne, List.reverse_reverse]

theorem fold_first_then {α : Type} (C : α → Except Exception Term) (j : Term) (ps : List α)
    (K : Term → Except Exception Term) :
    (ps.foldlM (fun acc e => step j acc (C e)) (.atom "first") >>= fun x => finish x >>= K) =
      (ps.mapM C >>= fun cs => K (Term.list (interL j cs))) := by
  rw [← bind_assoc, fold_first, bind_assoc]
  simp only [pure_bind]

/-- On a map that is no struct, `Enum.map_join/3` returns what
`Enum.map/2` and then `Enum.join/2` return, whenever either returns, for
a function whose calls no longer depend on the depth past `k`, at any
depth three past `k`: both visit the map's pairs in the order
`:maps.to_list/1` gives. -/
theorem joined_map (k n : Nat) (es : List (Term × Term)) (f : Term) (b : ByteArray)
    (h : Term.Bitstring.Valid b 0) (G : Term → Except Exception Term)
    (hp : ∀ n, Term.getMapKeys [.atom "__struct__"] (.map es) ≠ [.atom n])
    (hs : ∀ m, k ≤ m → ∀ x, (Dispatcher.ofTable Erlang.program.fun_table m).pure f #[x] = G x)
    (hn : k + 3 ≤ n) :
    Same (Elixir.Enum.«map_join/3» (Dispatcher.ofTable Erlang.program.fun_table n) (.map es) (.bitstring b 0 h) f)
      (Elixir.Enum.«map/2» (Dispatcher.ofTable Erlang.program.fun_table n) (.map es) f >>= fun l =>
        Elixir.Enum.«join/2» (Dispatcher.ofTable Erlang.program.fun_table n) l (.bitstring b 0 h)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [map_join_eq, intersperse_plain _ _ _ _ hp, fold_intersperse, enum_map_plain _ _ _ hp]
  have hg : ∀ m', k ≤ m' → ∀ e : Term × Term,
      (Dispatcher.ofTable Erlang.program.fun_table m').pure f #[.tuple #[e.1, e.2]] = G (.tuple #[e.1, e.2]) :=
    fun m' hm e => hs m' hm _
  rw [show m + 3 = (m + 1) + 2 from rfl, fold_plain]
  simp only [hg m (by omega), hg (m + 1) (by omega)]
  rw [show (m + 1) + 2 = m + 3 from rfl, bind_assoc, fold_first_then, foldlM_cons, ← mapM_pairs]
  have hpe := mapM_pairs (fun x => G x >>= e2s) es
  rw [← hpe]
  simp only [bind_assoc, pure_bind]
  have hr : ∀ ys : List Term, (Erlang.lists.«reverse/1» (ys.foldl (fun a y => Term.cons y a) .nil) >>= fun l =>
      Elixir.Enum.«join/2» (Dispatcher.ofTable Erlang.program.fun_table (m + 3)) l (.bitstring b 0 h)) =
      (ys.mapM e2s >>= fun zs => Erlang.erlang.«iolist_to_binary/1» (Term.list (interL (.bitstring b 0 h) zs))) := by
    intro ys
    rw [show (Term.nil : Term) = Term.list [] from rfl, foldl_cons_list, reverse1_list]
    simp only [List.append_nil, List.reverse_reverse, Except.ok_bind]
    exact join2_list _ _ _ _
  simp only [hr]
  exact (mapM_fuse G e2s (pairs es) _).symm

end JoinLaws
