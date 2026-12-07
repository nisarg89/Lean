import ArithmeticPrograms.QuadraticProgramming.DiagonalQPExplicitRationalParameters
import ArithmeticPrograms.Rational.RationalDyadicRadius
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPThresholdLocalBall
import Lax109476Proofs.NormalizedFeasibility

/-!
# A rational radius for the FE QP threshold ball

The local-ball theorem writes its explicit margin formula in real notation.
All its FE parameters are rational, so this module gives the identical
computable rational radius and the corresponding dyadic exponent.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Rational objective envelope used in the FE local-ball proof. -/
def spernerQPThresholdBallEnvelope (n m : ℕ) (lam V : ℚ) : ℚ :=
  let d := spernerQPVarCount n m
  let B := (4 * V + 1) + 1
  let Q := |lam|
  let C := max (((m / n : ℕ) : ℚ)) 1
  (d : ℚ) * (Q * B^2 + C * B)

/-- Exact rational version of the FE local-ball coordinate radius. -/
def spernerQPThresholdBallRadius (n m : ℕ)
    (lam V epsilon : ℚ) : ℚ :=
  let d := spernerQPVarCount n m
  let B := (4 * V + 1) + 1
  let Q := |lam|
  let C := max (((m / n : ℕ) : ℚ)) 1
  diagonalQPMarginRadiusQ d epsilon (1 / 4)
    (spernerQPThresholdBallEnvelope n m lam V) (d : ℚ) B Q C

/-- Casting the computable radius gives the exact real formula in the FE
coordinate-ball theorem. -/
theorem spernerQPThresholdBallRadius_cast (n m : ℕ)
    (lam V epsilon : ℚ) :
    (spernerQPThresholdBallRadius n m lam V epsilon : ℝ) =
      diagonalQPMarginRadius (spernerQPVarCount n m) (epsilon : ℝ)
        (1 / 4) (spernerQPThresholdBallEnvelope n m lam V : ℝ)
        (spernerQPVarCount n m : ℝ)
        (((4 * V + 1 : ℚ) : ℝ) + 1)
        |(lam : ℝ)| (max (((m / n : ℕ) : ℝ)) 1) := by
  simp [spernerQPThresholdBallRadius,
    diagonalQPMarginRadiusQ_cast]

/-- The FE envelope is nonnegative under the manuscript's input bounds. -/
theorem spernerQPThresholdBallEnvelope_nonneg (n m : ℕ)
    (lam V : ℚ) (hV : 0 ≤ V) :
    0 ≤ spernerQPThresholdBallEnvelope n m lam V := by
  unfold spernerQPThresholdBallEnvelope
  have hB : (0 : ℚ) ≤ (4 * V + 1) + 1 := by linarith
  positivity

/-- A positive threshold margin gives a strictly positive rational radius. -/
theorem spernerQPThresholdBallRadius_pos (n m : ℕ)
    (lam V epsilon : ℚ) (hV : 0 ≤ V) (hepsilon : 0 < epsilon) :
    0 < spernerQPThresholdBallRadius n m lam V epsilon := by
  let d := spernerQPVarCount n m
  let F := spernerQPThresholdBallEnvelope n m lam V
  let B : ℝ := (((4 * V + 1 : ℚ) : ℝ) + 1)
  let Q : ℝ := |(lam : ℝ)|
  let C : ℝ := max (((m / n : ℕ) : ℝ)) 1
  have hε : (0 : ℝ) < epsilon := by exact_mod_cast hepsilon
  have hF : (0 : ℝ) ≤ F := by
    exact_mod_cast spernerQPThresholdBallEnvelope_nonneg n m lam V hV
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB : 0 ≤ B := by
    dsimp [B]
    have hVreal : (0 : ℝ) ≤ V := by exact_mod_cast hV
    push_cast
    linarith
  have hQ : 0 ≤ Q := abs_nonneg _
  have hC : 0 ≤ C :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  have hbudget := diagonalQPMarginParameters_budget d (epsilon : ℝ)
    (1 / 4 : ℝ) (F : ℝ) (d : ℝ) B Q C
    hε (by norm_num) hF hd hB hQ hC
  have hδreal : 0 < diagonalQPMarginRadius d (epsilon : ℝ)
      (1 / 4) (F : ℝ) (d : ℝ) B Q C := hbudget.2.2.1
  have hcast := spernerQPThresholdBallRadius_cast n m lam V epsilon
  change (spernerQPThresholdBallRadius n m lam V epsilon : ℝ) =
    diagonalQPMarginRadius d (epsilon : ℝ)
      (1 / 4) (F : ℝ) (d : ℝ) B Q C at hcast
  rw [← hcast] at hδreal
  exact_mod_cast hδreal

/-- A dyadic exponent for the normalized FE ball. -/
def spernerQPThresholdBallExponent (n m B : ℕ)
    (lam V epsilon : ℚ) : ℕ :=
  rationalBallExponent
    (Lax109476Proofs.NormalizedFeasibility.outerScale
      (spernerQPVarCount n m) B)
    (spernerQPThresholdBallRadius n m lam V epsilon)

/-- The only FE-specific remaining exponent-size estimate is the binary
length of the explicit rational margin denominator. -/
theorem spernerQPThresholdBallExponent_size_le (n m B : ℕ)
    (lam V epsilon : ℚ) :
    spernerQPThresholdBallExponent n m B lam V epsilon ≤
      2 + Nat.size (Lax109476Proofs.NormalizedFeasibility.outerScale
        (spernerQPVarCount n m) B) +
      Nat.size (spernerQPThresholdBallRadius n m lam V epsilon).den := by
  exact rationalBallExponent_size_le
    (Lax109476Proofs.NormalizedFeasibility.outerScale
      (spernerQPVarCount n m) B)
    (spernerQPThresholdBallRadius n m lam V epsilon)

end FairDivision.FE
