module

public import Lynx

@[expose] public section

/-!
Facts about Lynx's terms the groups share, which Lynx states for atoms
but not for bitstrings: only the same bitstring is equal, or exactly
equal, to a bitstring. A `case` clause for a string matches what `==`
with it accepts, and `Rewrite` compares what a string lowers to.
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

end Terms
