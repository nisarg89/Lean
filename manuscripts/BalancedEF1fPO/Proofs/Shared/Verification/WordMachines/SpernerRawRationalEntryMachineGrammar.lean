import ArithmeticPrograms.Rational.RationalEntryStream
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Mathlib.Tactic

/-!
# Numeric-word grammar for one canonical FE rational entry

Mathlib's product encoding places all zigzag numerator bits before all
denominator bits. In the public FE bitstream, a numerator bit is the
three-word block `[1,0,b]`, a denominator bit is `[1,1,b]`, and one
zero word ends the entry. This exact grammar is the input contract for
the costed rational-entry accumulator.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalEntryMachineGrammar

open FairDivision.FE.Hardness.LiteralBitEmitterRAM

/-- One physical block for a Mathlib numerator or denominator bit. -/
def numeratorBitWords (b : Bool) : List ℕ := [1, 0, bitWord b]
def denominatorBitWords (b : Bool) : List ℕ := [1, 1, bitWord b]

/-- The canonical rational entry separates the two binary streams by the
second bit of each three-bit block. -/
theorem rationalEntry_bitWords_eq_fields (r : ℚ) :
    bitWords (rationalEntryBits r) =
      ((Computability.encodeNat (Equiv.intEquivNat r.num)).flatMap
        numeratorBitWords) ++
      ((Computability.encodeNat r.den).flatMap
        denominatorBitWords) ++ [0] := by
  simp [rationalEntryBits, rationalBinaryEncoding,
    integerBinaryEncoding, Computability.encodingProd,
    Computability.encodingNatBool, rationalSymbolBits,
    numeratorBitWords, denominatorBitWords,
    bitWords, bitWord, List.map_append, List.map_flatMap,
    List.flatMap_append, List.flatMap_map,
    List.flatMap_assoc, Function.comp_def] <;> rfl

/-- The physical zero terminator is the only one-word code at an entry
boundary; every data bit starts a three-word block with leading one. -/
theorem rationalEntry_bitWords_length (r : ℚ) :
    (bitWords (rationalEntryBits r)).length =
      1 + 3 * ((Computability.encodeNat
        (Equiv.intEquivNat r.num)).length +
        (Computability.encodeNat r.den).length) := by
  rw [rationalEntry_bitWords_eq_fields]
  simp [numeratorBitWords, denominatorBitWords,
    List.length_flatMap]
  omega

end FairDivision.FE.SpernerRawRationalEntryMachineGrammar
