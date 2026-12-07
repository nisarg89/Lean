import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZArbitraryBinaryDecode
import ArithmeticPrograms.Rational.RationalEntryFraming
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Data.Rat.Lemmas

/-!
# Pure height bound for the native canonical-entry normalizer

This proves the exact existing SpernerCanonicalEntryRAM.decoded_height
statement without importing its RAM parser or normalization program. The
actual arbitrary-word decoder and framing semantics remain unchanged.
Core Rat numerator/denominator bounds handle unreduced fractions and a zero
denominator; the native binary decoder bounds handle interleaved tracks and
noncanonical trailing-zero words. No canonical-input assumption is added.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryHeight

open FairDivision.FE FairDivision.FE.Hardness
open Lax109476Proofs.RationalArithmeticBounds

/-- Pure compatibility of the existing integer zigzag equivalence. No RAM
inverse-sign/magnitude implementation is needed to bound its decoded value. -/
private theorem inverse_integer_natAbs_le (n : ℕ) :
    (Equiv.intEquivNat.symm n).natAbs ≤ n := by
  have hForward : ∀ z : ℤ, z.natAbs ≤ Equiv.intEquivNat z := by
    intro z
    cases z with
    | ofNat k =>
        change k ≤ 2 * k
        omega
    | negSucc k =>
        change k + 1 ≤ 2 * k + 1
        omega
  simpa only [Equiv.apply_symm_apply] using hForward (Equiv.intEquivNat.symm n)

/-- Library rational normalization never increases either decoded field.
The zero-denominator branch is the existing total mkRat zero convention. -/
theorem decoded_mkRat_height (n d M : ℕ)
    (hn : n ≤ M) (hd : d ≤ M) (hM : 1 ≤ M) :
    Height (mkRat (Equiv.intEquivNat.symm n) d) M := by
  unfold Height
  by_cases hz : d = 0
  · subst d
    simpa using (show 0 ≤ M ∧ 1 ≤ M from ⟨Nat.zero_le M, hM⟩)
  · constructor
    · rw [Rat.num_mkRat, if_neg hz]
      exact (Int.natAbs_ediv_le_natAbs _ _).trans ((inverse_integer_natAbs_le n).trans hn)
    · rw [Rat.den_mkRat, if_neg hz]
      exact (Nat.div_le_self _ _).trans hd

/-- Exact child consumed by the native initialized parser/writer proof. -/
theorem decoded_height (bits : List Bool) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (h : parseRationalEntryPrefix bits = some (symbols, tail)) :
    Height (decodeRationalSymbolsDirect symbols) (2 ^ (bits.length + 1)) := by
  have hShape := parseRationalEntryPrefix_success_shape bits symbols tail h
  have hLength : symbols.length ≤ bits.length := by
    have hFramed : bits = HZTaggedEntryLoopRAM.framedEntryBits symbols tail := hShape
    rw [hFramed, HZPriceTableRAM.framedEntryBits_length]
    omega
  have hLeftLength : (symbols.filterMap Sum.getLeft?).length ≤ bits.length :=
    (List.length_filterMap_le Sum.getLeft? symbols).trans hLength
  have hRightLength : (symbols.filterMap Sum.getRight?).length ≤ bits.length :=
    (List.length_filterMap_le Sum.getRight? symbols).trans hLength
  have hn : decodeNaturalBits (symbols.filterMap Sum.getLeft?) ≤ 2 ^ (bits.length + 1) :=
    (decodeNaturalBits_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hLeftLength 1))
  have hd : decodeNaturalBits (symbols.filterMap Sum.getRight?) ≤ 2 ^ (bits.length + 1) :=
    (decodeNaturalBits_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hRightLength 1))
  exact decoded_mkRat_height _ _ _ hn hd (Nat.one_le_pow (bits.length + 1) 2 (by decide))

end FEBlueprint.ExistingCanonicalEntryHeight

#print axioms FEBlueprint.ExistingCanonicalEntryHeight.decoded_mkRat_height
#print axioms FEBlueprint.ExistingCanonicalEntryHeight.decoded_height
