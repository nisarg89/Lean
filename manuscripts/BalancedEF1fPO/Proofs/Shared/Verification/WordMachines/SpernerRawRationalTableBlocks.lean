import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import ArithmeticPrograms.Rational.RationalTableEntryStream
import Mathlib.Tactic

/-!
# Canonical FE table as existing costed rational-entry blocks

The hardness-side HZ price parser already implements the exact FE tagged
rational code, including Mathlib's binary normalization and zero-denominator
case. This bridge identifies its block list with the Section 3 row-major
valuation file. The later uniform loop can reuse the same one-entry body.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalTableBlocks

open FairDivision.FE.Hardness.HZPriceTableRAM
open FairDivision.FE.Hardness.HZTaggedEntryLoopRAM
open FairDivision.FE.Hardness

/-- The exact four-symbol stream of each row-major valuation. -/
def tableSymbols {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    List (List (Bool ⊕ Bool)) :=
  (rationalTableEntries v).map
    (fun q => rationalBinaryEncoding.encode q)

theorem tableSymbols_length {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (tableSymbols v).length = n * m := by
  simp [tableSymbols, rationalTableEntries_length]

/-- No conversion or alternative encoding is used: the HZ parser's
framed blocks concatenate to the FE table's public bitstream. -/
theorem entryBlocksBits_tableSymbols {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    entryBlocksBits (tableSymbols v) = rationalTableBits v := by
  rw [rationalTableBits_eq_entriesBits]
  unfold entryBlocksBits tableSymbols rationalEntriesBits
  rw [List.flatMap_map]
  apply congrArg (fun f : ℚ → List Bool => (rationalTableEntries v).flatMap f)
  funext q
  rfl

/-- Each decoded block is the original normalized rational. -/
theorem decoded_tableSymbols {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    (tableSymbols v).map decodeRationalSymbolsDirect =
      rationalTableEntries v := by
  have hq (q : ℚ) :
      decodeRationalSymbolsDirect
        (rationalBinaryEncoding.encode q) = q := by
    have h := rationalBinaryEncoding_decode_direct
      (rationalBinaryEncoding.encode q)
    rw [rationalBinaryEncoding.decode_encode] at h
    exact Option.some.inj h.symm
  simp [tableSymbols, Function.comp_def, hq]

end FairDivision.FE.SpernerRawRationalTableBlocks
