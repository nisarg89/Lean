import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingLookup
import ArithmeticPrograms.Rational.RationalEntryStream
import Mathlib.Data.List.Basic

/-!
# Bounded integer-entry recognition without runtime rational arithmetic

The semantic decoder below is used ONLY to specify the fixed lookup table's
constant values. The runtime function is native fixed List.lookup followed
by unary length. Its actual FP certificate comes from the finite lookup,
not an assumed polynomial runtime for the semantic rational decoder.
-/

set_option autoImplicit false

namespace FEBlueprint.NormalizedSourceFromExisting

open Complexity FairDivision.FE

/-- Compile-time interpretation used to populate constant lookup data. -/
def integerConstantValue (bits : List Bool) : ℕ :=
  match decodeRationalEntryPrefix bits with
  | none => 0
  | some (q, _) => q.num.natAbs

def integerEntryKeys (T : ℕ) : List (List Bool) :=
  (List.range (4 * T + 1)).map fun a : ℕ => rationalEntryBits (a : ℚ)

def integerEntryRules (T : ℕ) : List ((List Bool) × (List Bool)) :=
  (integerEntryKeys T).map fun key => (key, List.replicate (integerConstantValue key) true)

def integerEntryNumber (T : ℕ) (bits : List Bool) : ℕ :=
  (((integerEntryRules T).lookup bits).getD []).length

/-- Exact agreement for each integer from the fixed source alphabet. -/
theorem integerEntryNumber_eq (T a : ℕ) (ha : a ≤ 4 * T) :
    integerEntryNumber T (rationalEntryBits (a : ℚ)) = a := by
  have haRange : a ∈ List.range (4 * T + 1) := List.mem_range.mpr (by omega)
  have hMem : rationalEntryBits (a : ℚ) ∈ integerEntryKeys T := by
    unfold integerEntryKeys
    exact List.mem_map_of_mem (f := fun a : ℕ => rationalEntryBits (a : ℚ)) haRange
  have hDecode : decodeRationalEntryPrefix (rationalEntryBits (a : ℚ)) =
      some ((a : ℚ), []) := by
    simpa only [List.append_nil] using decodeRationalEntryPrefix_append (a : ℚ) []
  unfold integerEntryNumber integerEntryRules
  rw [List.lookup_graph _ hMem]
  simp [integerConstantValue, hDecode]

/-- The bounded integer reader is an actual unary FP function on ALL words,
with arbitrary off-alphabet behavior fixed by its lookup implementation. -/
theorem integerEntryNumber_unary (T : ℕ) : UnaryFn (integerEntryNumber T) :=
  UnaryFn.length (fixed_word_lookup_mem_FP (integerEntryRules T))

/-- Reuse the same bounded integer reader after any native FP entry reader. -/
theorem integerEntryNumber_after_reader_unary (T : ℕ)
    (read : List Bool → List Bool) (hRead : read ∈ FP) :
    UnaryFn (fun input => integerEntryNumber T (read input)) :=
  (integerEntryNumber_unary T).comp hRead

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.integerEntryNumber_eq
#print axioms FEBlueprint.NormalizedSourceFromExisting.integerEntryNumber_unary
#print axioms FEBlueprint.NormalizedSourceFromExisting.integerEntryNumber_after_reader_unary
