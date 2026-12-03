import EF1FPO.StronglyPolynomial.NativeSearchSetup
import EF1FPO.StronglyPolynomial.ShortTrialEnvelope

/-! A dimension-only reservation for the temporary geometry memory. -/

namespace EF1FPO.GeometryArena

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5EllipsoidNativeSearch
open V5EllipsoidSqrtBounds (rootExponent gridExponent scalarBudget stepLimit budgetExponent)
open Polynomial

noncomputable def reserved : Polynomial ℕ :=
  C (2048 + V5EllipsoidStepRAM.step.localBudget) + 4*X^2 +
    16*X + horizonPolynomial + 4*widthPolynomial + totalPolynomial 0

private theorem step_limit_le (D M d : ℕ) (hD : D ≤ d) (hM : M ≤ d) :
    limit D M ≤ horizonPolynomial.eval d := by
  simp only [limit, stepLimit, budgetExponent, horizonPolynomial, eval_add, eval_mul,
    eval_X, eval_ofNat, eval_one]
  gcongr

private theorem root_le_width (D M : ℕ) : rootExponent D M ≤ widthCap D M := by
  have scalar : rootExponent D M ≤ scalarBudget D M := by
    unfold scalarBudget V5EllipsoidSqrt.width
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (by omega)))
  have hm : rootExponent D M ≤ V5EllipsoidStepRAM.matrixHeight D M := by
    unfold V5EllipsoidStepRAM.matrixHeight
    omega
  unfold widthCap V5EllipsoidStepRAM.width V5EllipsoidMatrix.width V5EllipsoidMatrix.rawHeight
  omega

theorem cap_lt (D M n k d : ℕ) (hD : D ≤ d) (hM : M ≤ d) (hn : n ≤ d)
    (hk : k ≤ limit D M) : V5NativeSearchSetup.cap D M n k < reserved.eval d := by
  have hH : horizon D M ≤ limit D M := V5ShortTrialEnvelope.sign_horizon _ _
  obtain ⟨time, width⟩ := dimension_bounds D M d 0 0 hD hM (by simp) hH
  have hbudget : stepCap D M ≤ (totalPolynomial 0).eval d := by
    have hp : 0 < horizon D M := by unfold horizon V5SignSearch.queryBudget; positivity
    have hmul := Nat.le_mul_of_pos_left (stepCap D M+2+5) hp
    exact (show stepCap D M ≤ cost D M 0 + 1 by simp only [cost, Nat.zero_add]; omega).trans time
  have hroot := (root_le_width D M).trans width
  have hbracket : V5EllipsoidStepRAM.bracketExp D M ≤ widthCap D M := by
    unfold widthCap V5EllipsoidStepRAM.width V5EllipsoidMatrix.width
    omega
  have hgrid : gridExponent D k ≤ widthCap D M := by
    have he : gridExponent D k ≤ gridExponent D (limit D M) := by unfold gridExponent; omega
    unfold widthCap V5EllipsoidStepRAM.width V5EllipsoidMatrix.width
    omega
  have hstep := hk.trans (step_limit_le D M d hD hM)
  have sq : D * D ≤ d ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hD hD
  have hbracket' := hbracket.trans width
  have hgrid' := hgrid.trans width
  simp only [reserved, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat]
  unfold V5NativeSearchSetup.cap V5NativeSearchSetup.base V5NativeSearchSetup.layout V5NativeSearchSetup.matrixOrigin V5EllipsoidStepRAM.accuracyExp
  dsimp only
  omega

end EF1FPO.GeometryArena
