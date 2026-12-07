import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpendingComplete
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferencePrice

/-!
# Upper-reference price at the negative Claim 3 switch

The upper anchor/supply ratio pins its reference good near `U/2`,
independently of the current high-group target price `P`.  This is the
lower window needed to make reference goods strictly unattractive when
`P` is below its upper switch.  The middle group is in the target
account and has no such lower window.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

/-- The encoded upper endpoint lies in the elementary range `[0,4]`. -/
theorem upperEndpoint_zero_le_le_four (s : ThresholdMarketScale) :
    (0 : ℝ) ≤ (s.upperEndpoint : ℝ) ∧
      (s.upperEndpoint : ℝ) ≤ 4 := by
  have hkNat : 1 ≤ s.k :=
    (by decide : 1 ≤ 28032).trans s.k_lower
  have hk : (1 : ℚ) ≤ s.k := by exact_mod_cast hkNat
  have hk0 : (0 : ℚ) < s.k := by linarith
  have hden : (0 : ℚ) < 4 * (s.k : ℚ) := by positivity
  have hfrac0 : (0 : ℚ) ≤ 1 / (4 * (s.k : ℚ)) := by
    positivity
  have hfrac1 : (1 : ℚ) / (4 * (s.k : ℚ)) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hU0 : (0 : ℚ) ≤ s.upperEndpoint := by
    unfold upperEndpoint
    linarith
  have hU4 : s.upperEndpoint ≤ 4 := by
    unfold upperEndpoint
    linarith
  constructor
  · exact_mod_cast hU0
  · exact_mod_cast hU4

/-- The exact nominal lower inequality and the independent upper cap
imply a lower `U/2-η` window whenever `η` dominates `5ε`. -/
theorem upperReferencePrice_lowerSwitchWindow_of_uniform
    {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (v : Fin n)
    (ε η rU : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hηlower : 5 * ε ≤ η)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU) :
    (s.upperEndpoint : ℝ) / 2 - η ≤ rU ∧ rU ≤ 3 := by
  have hε12 : ε ≤ 1 / 12 := by linarith
  have hnom := s.upperReferencePrice_nominalLower_of_uniform
    G hG v ε rU hε12 x p hHZ hpriceU
  have hcap := s.upperReferencePrice_le_fiveHalves
    G hG v ε rU hε (by linarith : ε ≤ 1 / 100)
    x p hHZ hpriceU
  have hU := s.upperEndpoint_zero_le_le_four
  have hUhalf0 : (0 : ℝ) ≤ (s.upperEndpoint : ℝ) / 2 := by
    linarith [hU.1]
  have hUhalf2 : (s.upperEndpoint : ℝ) / 2 ≤ 2 := by
    linarith [hU.2]
  have hcoef : rU * ((s.upperEndpoint : ℝ) / 2) ≤ 5 := by
    have h := mul_le_mul_of_nonneg_right hcap hUhalf0
    nlinarith [h, hUhalf2]
  have herror :
      (rU * ((s.upperEndpoint : ℝ) / 2)) * ε ≤ 5 * ε :=
    mul_le_mul_of_nonneg_right hcoef hε
  constructor
  · nlinarith [hnom, herror, hηlower]
  · linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
