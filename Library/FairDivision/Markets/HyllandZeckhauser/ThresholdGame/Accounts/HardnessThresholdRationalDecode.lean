import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Gadgets.HardnessThresholdGadgetSolution

/-!
# Computable rational value classification for the FE threshold source

The mathematical solution decoder above uses real values. A word-level search
reduction will receive rational threshold values and must classify them by
rational comparisons. The two classifications coincide under the canonical
embedding into the reals. This file does not assert a polynomial running-time
bound for rational arithmetic or word parsing.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A rational-comparison implementation of the three-valued decoder. -/
def thresholdDecodeRational (κ x : ℚ) : PureValue :=
  if x ≤ κ then .zero else if 1 - κ ≤ x then .one else .garbage

theorem thresholdDecodeRational_eq_real (κ x : ℚ) :
    thresholdDecodeRational κ x = thresholdDecode (κ : ℝ) (x : ℝ) := by
  have hlow : x ≤ κ ↔ (x : ℝ) ≤ (κ : ℝ) :=
    (Rat.cast_le (K := ℝ) (p := x) (q := κ)).symm
  have hhigh : (1 : ℚ) - κ ≤ x ↔
      (1 : ℝ) - (κ : ℝ) ≤ (x : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_one] using
      (Rat.cast_le (K := ℝ) (p := (1 : ℚ) - κ) (q := x)).symm
  simp only [thresholdDecodeRational, thresholdDecode, ← hlow, ← hhigh]

theorem thresholdRationalGraphSolution_pureCircuit
    {n m : ℕ} (C : PureCircuit n m)
    (z : Fin (n + m * 4) → ℚ) (hC : C.WellFormed)
    (hsol : (thresholdGraphOfPureCircuit C).IsRationalThresholdSolution
      thresholdTolerance z) :
    C.IsSolution (fun v =>
      thresholdDecodeRational thresholdTolerance
        (z (thresholdGadgetVertexEquiv n m (thresholdOriginal v)))) := by
  have hκ : ((thresholdTolerance : ℚ) : ℝ) < 1 / 6 :=
    thresholdTolerance_real_lt_one_sixth
  have hreal := thresholdGraphSolution_pureCircuit C
    (thresholdTolerance : ℝ) (fun i => (z i : ℝ)) hC hκ hsol
  simpa only [thresholdDecodeRational_eq_real] using hreal

end FairDivision.FE.Hardness
