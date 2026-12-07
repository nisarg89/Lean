import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentFullPreprocessorBaseBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductInputWordBits
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductInputData
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Affine bit bound for the fixed-agent FE preprocessor

At fixed positive agent count, the bit cap of the actual RAM base is
affine in the grouped rational input length. This module keeps the
coefficient calculation separate from the RAM-to-TM transfer.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding

/-- Constant part of the eta-denominator width bound at fixed `n`. -/
def fixedAgentEtaAffineConstant (n : ℕ) : ℕ :=
  18 + 7 * (8 + Nat.size n +
    (n + 1) * ((n + 1) + 14 + Nat.size (n + 1)))

/-- Slope of the eta-denominator width bound at fixed `n`. -/
def fixedAgentEtaAffineSlope (n : ℕ) : ℕ :=
  7 * (3 + 6 * (n + 1))

/-- Constant part of the full RAM-base width bound. -/
def fixedAgentPreprocessorAffineConstant (n : ℕ) : ℕ :=
  3000 + 200 * (Nat.size n + 2 + fixedAgentEtaAffineConstant n)

/-- Slope of the full RAM-base width bound. -/
def fixedAgentPreprocessorAffineSlope (n : ℕ) : ℕ :=
  200 * (3 + fixedAgentEtaAffineSlope n)

/-- The item count and both variable dimension widths are covered by
the original rational word tape's encoded length. -/
theorem fixedAgentProduct_dimension_widths_le_input
    {n : ℕ} (hn : 0 < n) (a : FixedAgentProductInput n) :
    let ℓ := bitSize (fixedAgentProductInputWords a)
    a.m ≤ ℓ ∧ Nat.size a.m ≤ ℓ ∧
      Nat.size (n * a.m) ≤ ℓ ∧
      rationalTableInputBits a.values ≤ ℓ := by
  dsimp
  have hN : n * a.m ≤
      bitSize (fixedAgentProductInputWords a) := by
    simpa [fixedAgentProductInputWords] using
      fixedAgentValuation_coordinates_le_bits a.values
  have hmN : a.m ≤ n * a.m := by
    calc
      a.m = 1 * a.m := by simp
      _ ≤ n * a.m := Nat.mul_le_mul_right a.m hn
  have hL : rationalTableInputBits a.values ≤
      bitSize (fixedAgentProductInputWords a) := by
    simpa [fixedAgentProductInputWords] using
      rationalTableInputBits_le_fixedAgentValuationWords a.values
  exact ⟨hmN.trans hN,
    (Lax109476Proofs.RationalSizeBounds.size_le_self a.m).trans
      (hmN.trans hN),
    (Lax109476Proofs.RationalSizeBounds.size_le_self
      (n * a.m)).trans hN, hL⟩

/-- The explicit eta bound becomes affine in the grouped input length.
The product with `n + 1` is constant at fixed agent count. -/
theorem fixedAgentProductEtaDenominatorBitCap_affine
    {n m L ℓ : ℕ}
    (hm : Nat.size m ≤ ℓ) (hL : L ≤ ℓ) :
    fixedAgentProductEtaDenominatorBitCap n m L ≤
      fixedAgentEtaAffineConstant n +
        fixedAgentEtaAffineSlope n * ℓ := by
  have hInner :
      (n + 1) +
          (2 + Nat.size (n + 1) +
            2 * (3 + Nat.size m + (2 + 2 * L))) ≤
        (n + 1) + 14 + Nat.size (n + 1) + 6 * ℓ := by
    omega
  have hGram := Nat.mul_le_mul_left (n + 1) hInner
  have hExpanded :
      18 + 7 *
          (8 + Nat.size n +
            (n + 1) *
              ((n + 1) + 14 + Nat.size (n + 1) + 6 * ℓ) +
            3 * ℓ) =
        fixedAgentEtaAffineConstant n +
          fixedAgentEtaAffineSlope n * ℓ := by
    dsimp [fixedAgentEtaAffineConstant,
      fixedAgentEtaAffineSlope]
    ring
  rw [← hExpanded]
  dsimp [fixedAgentProductEtaDenominatorBitCap]
  omega

/-- The actual RAM base needs only a linear number of bits in the
ordinary grouped valuation input, uniformly over the item count. -/
theorem fixedAgentFullPreprocessorBase_bits_affine
    {n : ℕ} (hn : 0 < n) (a : FixedAgentProductInput n) :
    Nat.size (fixedAgentFullPreprocessorBase a.values) ≤
      fixedAgentPreprocessorAffineConstant n +
        fixedAgentPreprocessorAffineSlope n *
          bitSize (fixedAgentProductInputWords a) := by
  let ℓ := bitSize (fixedAgentProductInputWords a)
  obtain ⟨_, hm, hN, hL⟩ :=
    fixedAgentProduct_dimension_widths_le_input hn a
  have hD := fixedAgentProductEtaDenominatorBitCap_affine
    (n := n) (m := a.m) (L := rationalTableInputBits a.values)
    (ℓ := bitSize (fixedAgentProductInputWords a)) hm hL
  have hBase := fixedAgentFullPreprocessorBase_bits_le
    hn a.values
  have hExpanded :
      3000 + 200 *
        (Nat.size n + 2 + fixedAgentEtaAffineConstant n +
          (3 + fixedAgentEtaAffineSlope n) * ℓ) =
      fixedAgentPreprocessorAffineConstant n +
        fixedAgentPreprocessorAffineSlope n * ℓ := by
    dsimp [fixedAgentPreprocessorAffineConstant,
      fixedAgentPreprocessorAffineSlope]
    ring
  rw [← hExpanded]
  dsimp [fixedAgentPreprocessorBaseBitCap] at hBase
  have hLinear :
      Nat.size n + Nat.size a.m + Nat.size (n * a.m) +
          rationalTableInputBits a.values +
          fixedAgentProductEtaDenominatorBitCap n a.m
            (rationalTableInputBits a.values) ≤
        Nat.size n + 2 + fixedAgentEtaAffineConstant n +
          3 * ℓ + fixedAgentEtaAffineSlope n * ℓ := by
    dsimp only [ℓ]
    omega
  have hDistribute :
      (3 + fixedAgentEtaAffineSlope n) * ℓ =
        3 * ℓ + fixedAgentEtaAffineSlope n * ℓ := by
    ring
  rw [hDistribute]
  omega

end FairDivision.FE
