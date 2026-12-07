import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedAccuracyChoice
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPThresholdEnvelopeHeight
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Input-only rational heights for selected FE QP accuracy

The classifier height is fixed before the approximation tolerance is
selected. All numerical caps below depend on that classifier height;
none uses the later search height.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSelectedAccuracyHeight

open FairDivision.FE
open SpernerQPSelectedAccuracyChoice
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

/-- A numeric numerator-and-denominator cap for the active-row resolution. -/
def resolutionHeight (n m Hclass : ℕ) : ℕ :=
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m Hclass
  let C := 4 * Hclass ^ 6
  ((D ^ 2 * C) ^ 2) * 8

def targetHeight (n m Hclass : ℕ) : ℕ :=
  Hclass * (resolutionHeight n m Hclass) ^ 2

def toleranceHeight (n m Hclass : ℕ) : ℕ :=
  targetHeight n m Hclass * 8

theorem resolution_height (n m Hclass : ℕ) (hH : 1 ≤ Hclass) :
    Height (spernerQPSelectedActiveResolutionEta n m Hclass)
      (resolutionHeight n m Hclass) := by
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m Hclass
  let C := 4 * Hclass ^ 6
  let Q := D ^ 2 * C
  have hD : 1 ≤ D := by
    dsimp [D, spernerQPKKTSelectedFullCoordinateDenCap]
    have hp : 0 < 2 ^
      spernerQPKKTSelectedFullPolynomialDenBitBudget n m Hclass :=
      pow_pos (by decide) _
    omega
  have hC : 1 ≤ C := by
    dsimp [C]
    have hp := Nat.one_le_pow 6 Hclass (by omega)
    omega
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have hp := Nat.one_le_pow 2 D hD
    have hm := Nat.mul_le_mul hp hC
    omega
  have hone : Height (1 : ℚ) 1 := height_nat 1 1 le_rfl le_rfl
  have height : Height (8 : ℚ) 8 := height_nat 8 8 le_rfl (by omega)
  have hq : Height (Q : ℚ) Q := height_nat Q Q le_rfl hQ
  have hq2 : Height ((Q : ℚ) ^ 2) (Q ^ 2) :=
    height_pow (Q : ℚ) Q 2 hq
  have hgap : Height ((1 : ℚ) / ((Q : ℚ) ^ 2)) (Q ^ 2) := by
    simpa only [one_mul] using
      (height_div (1 : ℚ) ((Q : ℚ) ^ 2) 1 (Q ^ 2) hone hq2)
  have hη : Height (((1 : ℚ) / ((Q : ℚ) ^ 2)) / 8)
      ((Q ^ 2) * 8) := height_div _ _ _ _ hgap height
  simpa only [spernerQPSelectedActiveResolutionEta,
    spernerQPActiveResolutionEta, resolutionHeight, D, C, Q]
    using hη

theorem targetGap_height (n m Hclass : ℕ) (lam : ℚ)
    (hH : 1 ≤ Hclass) (hlam : Height lam Hclass) :
    Height (targetGap n m Hclass lam)
      (targetHeight n m Hclass) := by
  have hη := resolution_height n m Hclass hH
  have hη2 := height_pow
    (spernerQPSelectedActiveResolutionEta n m Hclass)
    (resolutionHeight n m Hclass) 2 hη
  simpa only [targetGap, targetHeight] using
    (height_mul lam
      ((spernerQPSelectedActiveResolutionEta n m Hclass) ^ 2)
      Hclass ((resolutionHeight n m Hclass) ^ 2) hlam hη2)

theorem selectedTolerance_height (n m Hclass : ℕ) (lam : ℚ)
    (hH : 1 ≤ Hclass) (hlam : Height lam Hclass) :
    Height (selectedTolerance n m Hclass lam)
      (toleranceHeight n m Hclass) := by
  have ht := targetGap_height n m Hclass lam hH hlam
  have h8 : Height (8 : ℚ) 8 := height_nat 8 8 le_rfl (by omega)
  simpa only [selectedTolerance, toleranceHeight] using
    (height_div (targetGap n m Hclass lam) 8
      (targetHeight n m Hclass) 8 ht h8)

theorem envelope_height (n m Hclass : ℕ) (lam V : ℚ)
    (hH : 1 ≤ Hclass)
    (hd : spernerQPVarCount n m ≤ Hclass) (hm : m ≤ Hclass)
    (hlam : Height lam Hclass) (hV : Height V Hclass) :
    Height (spernerQPThresholdBallEnvelope n m lam V)
      (8192 * Hclass ^ 6) :=
  spernerQPThresholdBallEnvelope_height n m lam V Hclass
    hH hd hm hlam hV

end FairDivision.FE.SpernerQPSelectedAccuracyHeight
