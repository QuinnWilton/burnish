module

public import Lynx
public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-!
Facts about Lynx's terms the groups share, which Lynx states for atoms
but not for bitstrings: only the same bitstring is equal, or exactly
equal, to a bitstring. A `case` clause for a string matches what `==`
with it accepts. `Rewrite` compares what a string lowers to. And
`IsBool`: what returns a boolean, through `&&`, `||` and `=:=`.
-/

namespace Terms

open Lynx

/-- Only the same bitstring is equal to a bitstring, as for an atom
(`Term.compare_eq_atom`). -/
theorem compare_eq_bitstring (a : Term) (bytes : ByteArray) (bits : Fin 8)
    (valid : Term.Bitstring.Valid bytes bits) :
    Term.compare (Term.fuel a (.bitstring bytes bits valid)) a (.bitstring bytes bits valid) = .eq ↔
      a = .bitstring bytes bits valid := by
  cases a <;> rw [Term.compare_step] <;> simp [Term.Compare.compareStep]
  rename_i other otherBits otherValid
  constructor
  · exact Term.Bitstring.eq_of_toBits_eq otherValid valid
  · rintro ⟨rfl, rfl⟩; rfl

/-- Only the same bitstring is exactly equal to a bitstring. -/
theorem compareExact_eq_bitstring (a : Term) (bytes : ByteArray) (bits : Fin 8)
    (valid : Term.Bitstring.Valid bytes bits) :
    Term.compareExact (Term.fuel a (.bitstring bytes bits valid)) a (.bitstring bytes bits valid) =
      .eq ↔ a = .bitstring bytes bits valid := by
  cases a <;> rw [Term.compareExact_step] <;> simp [Term.Compare.compareStep]
  rename_i other otherBits otherValid
  constructor
  · exact Term.Bitstring.eq_of_toBits_eq otherValid valid
  · rintro ⟨rfl, rfl⟩; rfl

/-! Computations that return a boolean, as the side conditions and the
analyses do. -/

/-- A computation that returns a boolean. -/
abbrev IsBool (r : Except Exception Term) : Prop :=
  r = .ok (.atom "true") ∨ r = .ok (.atom "false")

theorem andAlso_bool {a b : Except Exception Term} {bb : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.andAlso a b bb) := by
  rcases ha with rfl | rfl
  · simpa using hb
  · simp [IsBool]

theorem orElse_bool {a b : Except Exception Term} {bb : Bool} (ha : IsBool a) (hb : IsBool b) :
    IsBool (Lynx.Except.orElse a b bb) := by
  rcases ha with rfl | rfl
  · simp [IsBool]
  · simpa using hb

theorem exact_bool (a b : Term) : IsBool (Erlang.erlang.«=:=/2» a b) := by
  unfold Erlang.erlang.«=:=/2»
  split <;> simp [IsBool, Term.true, Term.false]

end Terms
