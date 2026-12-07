import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTablePrefix
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import Mathlib.Tactic

/-!
# Uniform bound for one input rational

The existing exact rational-entry reader charges the size of the
unreduced denominator code. Every such code is read from the physical
input, so one query-length ruler bounds each iteration of the future
fixed counted table parser. The resulting total scan is quadratic in
that length, which is sufficient for FP membership.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalEntryUniformCost

open FairDivision.FE.Hardness
open HZPriceEntryRAM HZPriceTableRAM HZTaggedEntryLoopRAM

/-- The Mathlib decoder can add one bit for a noncanonical trailing
zero; this bound covers that case as well. -/
theorem denominatorCode_size_le
    (symbols : List (Bool ⊕ Bool)) :
    Nat.size (entryDenominatorCode symbols) ≤
      symbols.length + 1 := by
  have hlen := HZTaggedEntryLoopRAM.filterRight_length_le symbols
  have hcode := decodeNaturalBits_lt_pow
    (symbols.filterMap Sum.getRight?)
  have hpow :
      2 ^ ((symbols.filterMap Sum.getRight?).length + 1) ≤
        2 ^ (symbols.length + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.size_le.mpr (hcode.trans_le hpow)

/-- The per-entry price-reader allowance is linear in the length of the
entire source word, regardless of the rational value's magnitude. -/
theorem oneEntryCost_le
    (symbols : List (Bool ⊕ Bool)) (L : ℕ)
    (hL : (framedEntryBits symbols []).length ≤ L) :
    100 * symbols.length +
      36 * (entryDenominatorCode symbols).size + 99 ≤
      136 * L + 135 := by
  have hden := denominatorCode_size_le symbols
  have hsymbols : symbols.length ≤ L := by
    rw [HZPriceTableRAM.framedEntryBits_length] at hL
    omega
  omega

/-- A power-of-two bound for the full physical suffix implies all
machine-word guards of its first rational block. -/
theorem firstEntry_guards
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) (L : ℕ)
    (hL : (framedEntryBits symbols tail).length ≤ L)
    (hB : 2 ^ (L + 1) < B) :
    (FairDivision.FE.Hardness.LiteralBitEmitterRAM.bitWords
      (framedEntryBits symbols tail)).length < B ∧
      2 ^ (symbols.length + 1) < B := by
  have hpow :
      2 ^ ((framedEntryBits symbols tail).length + 1) < B :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans_lt hB
  exact entryBoundsOfWholeWord B symbols tail hpow

end FairDivision.FE.SpernerRawRationalEntryUniformCost
