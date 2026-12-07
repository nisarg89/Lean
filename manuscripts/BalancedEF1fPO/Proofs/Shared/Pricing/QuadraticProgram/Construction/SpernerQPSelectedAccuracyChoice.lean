import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridQPSplitHeights
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedActiveClassifier
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPThresholdEnvelopeHeight
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Accuracy selected before the FE QP search height

The exact active-row resolution uses only the input height of valuations,
weights, rho, lambda and M0. We first choose epsilon as one eighth of
the permitted objective gap. We then choose enough bisection turns from
the rational objective envelope and that same gap. The search height,
which includes epsilon, is selected only afterward.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSelectedAccuracyChoice

open FairDivision.FE
open SpernerRawGridQPCommonHeight
open SpernerRawGridQPSplitHeights
open Lax109476Proofs.RationalArithmeticBounds
open CRNT.Analysis.SpernerN

/-- The classifier's strict objective-gap target, fixed without
reference to the later approximation tolerance. -/
def targetGap (n m Hclass : ℕ) (lam : ℚ) : ℚ :=
  lam * (spernerQPSelectedActiveResolutionEta n m Hclass) ^ 2

def selectedTolerance (n m Hclass : ℕ) (lam : ℚ) : ℚ :=
  targetGap n m Hclass lam / 8

/-- A purely rational, exact stopping count. All numerator/denominator
operations are on already selected caller parameters, not on the QP
optimizer. -/
def selectedTurns (n m Hclass : ℕ) (lam V : ℚ) : ℕ :=
  let F := spernerQPThresholdBallEnvelope n m lam V
  let eps := selectedTolerance n m Hclass lam
  let t := targetGap n m Hclass lam
  Nat.size (4 * (2 * rationalCap F + rationalCap eps) * t.den)

private theorem positive_rational_ge_inv_den
    (q : ℚ) (hq : 0 < q) :
    (1 : ℚ) / q.den ≤ q := by
  have hnumInt : (1 : ℤ) ≤ q.num := by
    have hp := Rat.num_pos.mpr hq
    omega
  have hnum : (1 : ℚ) ≤ (q.num : ℚ) := by
    exact_mod_cast hnumInt
  have hden : (0 : ℚ) < q.den := by
    exact_mod_cast q.den_pos
  calc
    (1 : ℚ) / q.den ≤ (q.num : ℚ) / q.den :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ = q := q.num_div_den

private theorem selectedTurns_gap_generic
    (F t : ℚ) (hF : 0 ≤ F) (ht : 0 < t) :
    let eps := t / 8
    let K := Nat.size
      (4 * (2 * rationalCap F + rationalCap eps) * t.den)
    ((F + eps) - (-F)) / (2 : ℚ) ^ K + eps < t := by
  dsimp only
  let eps := t / 8
  let M := 4 * (2 * rationalCap F + rationalCap eps) * t.den
  let K := Nat.size M
  have heps : 0 < eps := by dsimp [eps]; positivity
  have hFcap := spernerQP_abs_le_height F
    (rationalCap F) (rationalCap_height F)
  have hepscap := spernerQP_abs_le_height eps
    (rationalCap eps) (rationalCap_height eps)
  have hwidth : (F + eps) - (-F) ≤
      ((2 * rationalCap F + rationalCap eps : ℕ) : ℚ) := by
    have hF' : F ≤ (rationalCap F : ℚ) :=
      (le_abs_self F).trans hFcap
    have heps' : eps ≤ (rationalCap eps : ℚ) :=
      (le_abs_self eps).trans hepscap
    push_cast
    linarith
  have hden : (0 : ℚ) < t.den := by
    exact_mod_cast t.den_pos
  have hden4 : (0 : ℚ) < 4 * t.den := by positivity
  have hpow : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have hM : (M : ℚ) < (2 : ℚ) ^ K := by
    exact_mod_cast (Nat.lt_size_self M)
  have hwidthM :
      4 * ((F + eps) - (-F)) * (t.den : ℚ) ≤
        (M : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hwidth
      (le_of_lt hden)
    have hfour := mul_le_mul_of_nonneg_left hmul
      (by norm_num : (0 : ℚ) ≤ 4)
    simpa only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using hfour
  have hsmall : ((F + eps) - (-F)) / (2 : ℚ) ^ K <
      1 / (4 * (t.den : ℚ)) := by
    apply (div_lt_div_iff₀ hpow hden4).mpr
    simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using
      hwidthM.trans_lt hM
  have htarget := positive_rational_ge_inv_den t ht
  have hquarter : 1 / (4 * (t.den : ℚ)) ≤ t / 4 := by
    calc
      1 / (4 * (t.den : ℚ)) = ((1 : ℚ) / t.den) * (1 / 4) := by
        field_simp [ne_of_gt hden]
      _ ≤ t * (1 / 4) :=
        mul_le_mul_of_nonneg_right htarget (by norm_num)
      _ = t / 4 := by ring
  have hepsEq : eps = t / 8 := rfl
  linarith

/-- The chosen tolerance and turn count make the actual bisection
objective guarantee strictly strong enough for exact active recovery. -/
theorem selected_accuracy_gap
    (n m Hclass : ℕ) (lam V : ℚ)
    (hV : 0 ≤ V) (hlam : 0 < lam)
    (hH : 1 ≤ Hclass) :
    let F := spernerQPThresholdBallEnvelope n m lam V
    let eps := selectedTolerance n m Hclass lam
    let K := selectedTurns n m Hclass lam V
    0 < eps ∧
    ((F + eps) - (-F)) / (2 : ℚ) ^ K + eps <
      targetGap n m Hclass lam := by
  dsimp only
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m Hclass
  let C := 4 * Hclass ^ 6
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
  have heta := spernerQPActiveResolutionEta_spec D C hD hC
  have hetaPos : 0 < spernerQPSelectedActiveResolutionEta n m Hclass := by
    change 0 < spernerQPActiveResolutionEta D C
    exact heta.1
  have ht : 0 < targetGap n m Hclass lam := by
    dsimp only [targetGap]
    exact mul_pos hlam (pow_pos hetaPos 2)
  have hF := spernerQPThresholdBallEnvelope_nonneg n m lam V hV
  have hgeneric := selectedTurns_gap_generic
    (spernerQPThresholdBallEnvelope n m lam V)
    (targetGap n m Hclass lam) hF ht
  dsimp [selectedTolerance, selectedTurns] at hgeneric ⊢
  exact ⟨by positivity, hgeneric⟩

end FairDivision.FE.SpernerQPSelectedAccuracyChoice
