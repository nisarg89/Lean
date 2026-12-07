import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalTaggedBitLoopRAM
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBitsBridge

/-!
# Tagged binary loops and the public FE rational entry code

The public rational codec is Mathlib's product of a zigzag integer code and
a natural denominator code, with each alphabet symbol written in three
Boolean bits. The two tagged binary loops below are exactly those two
tracks, followed by the one-bit end marker.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalTaggedBitLoopRAM

/-- The public rational-entry bitstream is the numerator's tagged binary
digits, then the denominator's tagged binary digits, then one end marker. -/
theorem rationalEntryBits_eq_tagged (q : ℚ) :
    FairDivision.FE.rationalEntryBits q =
      taggedBits false (Equiv.intEquivNat q.num).bits ++
      taggedBits true q.den.bits ++ [false] := by
  change
    (((Computability.encodeNat (Equiv.intEquivNat q.num)).map Sum.inl ++
      (Computability.encodeNat q.den).map Sum.inr).flatMap
        FairDivision.FE.rationalSymbolBits) ++ [false] = _
  rw [encodeNat_eq_bits, encodeNat_eq_bits]
  simp [taggedBits, FairDivision.FE.rationalSymbolBits,
    List.flatMap_append, List.flatMap_map,
    Function.comp_def, List.append_assoc]

/-- The natural-word output of the two fixed tagged loops, followed by a
literal zero, is exactly the IMP+ representation of the FE rational code. -/
theorem rationalEntryBitWords_eq_tagged (q : ℚ) :
    LiteralBitEmitterRAM.bitWords
      (FairDivision.FE.rationalEntryBits q) =
      taggedBitWords false (Equiv.intEquivNat q.num).bits ++
      taggedBitWords true q.den.bits ++ [0] := by
  rw [rationalEntryBits_eq_tagged]
  simp [LiteralBitEmitterRAM.bitWords,
    taggedBitWords, List.map_append,
    LiteralBitEmitterRAM.bitWord, List.append_assoc]

end FairDivision.FE.Hardness
