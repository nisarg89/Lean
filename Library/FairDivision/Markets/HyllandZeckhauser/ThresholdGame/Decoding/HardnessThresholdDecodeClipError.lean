import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdIdealResidual
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketDecoderBasic

/-!
# Clipping and incident-error propagation in Claim 3

The source proof compares untruncated encoded prices to clipped decoder
values.  Incoming degree at most two and the signed wire-error estimate
then give a quantitative residual approximation.  The actual price-window
and wire-error inequalities must be proved from the market separately.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If an encoded price lies in `[0,1+τ]`, clipping removes between zero
and `τ`. -/
theorem clipUnit_sub_error
    (t τ : ℝ) (hτ : 0 ≤ τ) (ht0 : 0 ≤ t) (htop : t ≤ 1 + τ) :
    0 ≤ t - ThresholdMarketScale.clipUnit t ∧
      t - ThresholdMarketScale.clipUnit t ≤ τ := by
  have hmin0 : (0 : ℝ) ≤ min 1 t := le_min (by norm_num) ht0
  have hclip : ThresholdMarketScale.clipUnit t = min 1 t := by
    unfold ThresholdMarketScale.clipUnit
    exact max_eq_right hmin0
  rw [hclip]
  constructor
  · exact sub_nonneg.mpr (min_le_right _ _)
  · rcases le_total t 1 with ht | ht
    · rw [min_eq_right ht]
      linarith
    · rw [min_eq_left ht]
      linarith

/-- Approximate Claim 2 permits a price below `L` as well as above `U`.
For a normalized encoded price in `[-lowerError,1+τ]`, the clipping error has
absolute value at most `max lowerError τ`. -/
theorem clipUnit_abs_error
    (t lowerError τ : ℝ) (hlowerError : 0 ≤ lowerError) (hτ : 0 ≤ τ)
    (hlow : -lowerError ≤ t) (hhigh : t ≤ 1 + τ) :
    |t - ThresholdMarketScale.clipUnit t| ≤ max lowerError τ := by
  rcases le_total t 0 with ht0 | ht0
  · have ht1 : t ≤ 1 := by linarith
    have hclip : ThresholdMarketScale.clipUnit t = 0 := by
      simp [ThresholdMarketScale.clipUnit, min_eq_right ht1,
        max_eq_left ht0]
    rw [hclip]
    apply abs_le.mpr
    constructor <;> linarith [le_max_left lowerError τ]
  · rcases le_total t 1 with ht1 | ht1
    · have hclip : ThresholdMarketScale.clipUnit t = t := by
        simp [ThresholdMarketScale.clipUnit, min_eq_right ht1,
          max_eq_right ht0]
      rw [hclip]
      simp [le_max_iff, hlowerError, hτ]
    · have hclip : ThresholdMarketScale.clipUnit t = 1 := by
        simp [ThresholdMarketScale.clipUnit, min_eq_left ht1]
      rw [hclip]
      apply abs_le.mpr
      constructor <;> linarith [le_max_right lowerError τ]

/-- The paper's clipping plus wire-error calculation, before instantiating
its concrete `O_a(1/K+τ+K²ε)` error.  A self-loop's signed error enters
both incident sums, as required by the exact residual identity. -/
theorem targetResidual_clip_estimate
    {α : Type*} [DecidableEq α]
    (incoming : Finset α) (ξ z : α → ℝ)
    (Φ signedWireError edgeError clipError : ℝ)
    (hcard : incoming.card ≤ 2)
    (hclipNonneg : 0 ≤ clipError)
    (hclip : ∀ u ∈ incoming, |ξ u - z u| ≤ clipError)
    (hresidual : Φ = 2 * (∑ u ∈ incoming, ξ u) - 1 - signedWireError)
    (herror : |signedWireError| / 2 ≤ edgeError) :
    |Φ / 2 - ((∑ u ∈ incoming, z u) - 1 / 2)| ≤
      edgeError + 2 * clipError := by
  classical
  have hsumAbs :
      |∑ u ∈ incoming, (ξ u - z u)| ≤
        ∑ u ∈ incoming, |ξ u - z u| := by
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum : (∑ u ∈ incoming, |ξ u - z u|) ≤
      (incoming.card : ℝ) * clipError := by
    calc
      (∑ u ∈ incoming, |ξ u - z u|) ≤
          ∑ _u ∈ incoming, clipError := by
            apply Finset.sum_le_sum
            intro u hu
            exact hclip u hu
      _ = (incoming.card : ℝ) * clipError := by simp
  have hcount : (incoming.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hsumBound : |∑ u ∈ incoming, (ξ u - z u)| ≤
      2 * clipError := by
    have hmul := mul_nonneg (sub_nonneg.mpr hcount) hclipNonneg
    nlinarith
  have herrorBound : |signedWireError / 2| ≤ edgeError := by
    simpa [abs_div] using herror
  have hsplit : (∑ u ∈ incoming, (ξ u - z u)) =
      (∑ u ∈ incoming, ξ u) - (∑ u ∈ incoming, z u) := by
    rw [Finset.sum_sub_distrib]
  calc
    |Φ / 2 - ((∑ u ∈ incoming, z u) - 1 / 2)| =
        |(∑ u ∈ incoming, (ξ u - z u)) - signedWireError / 2| := by
          rw [hresidual, hsplit]
          ring
    _ ≤ |∑ u ∈ incoming, (ξ u - z u)| +
          |signedWireError / 2| := by
          simpa only [sub_zero,zero_sub,abs_neg] using
            abs_sub_le (∑u∈incoming,(ξ u-z u)) (0 : ℝ) (signedWireError/2)
    _ ≤ edgeError + 2 * clipError := by linarith

end FairDivision.FE.Hardness
