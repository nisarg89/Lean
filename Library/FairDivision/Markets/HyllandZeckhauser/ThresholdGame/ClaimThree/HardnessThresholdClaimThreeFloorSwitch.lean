import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimThreeFloorSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorTargetValue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorCommonDualBounds

/-!
# Actual-market floor switch in Claim 3

The generic reduced-slack estimate is specialized to the named floor buyers
and their low/middle target goods.  The two price-gap inequalities and a
compact target-price cap remain explicit Claim 2 inputs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Above the decoded high-price switch, the actual floor population's
low/middle target expenditure obeys the manuscript reduced-slack bound. -/
theorem floorBuyerFin_targetExpenditure_mul_switchGap_le
    (hG : G.IsAdmissible) (v : Fin n)
    (gR : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε δ P q m r β μ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hβ : 1 / 4 ≤ β)
    (hqgap : δ / 8 ≤ q - r / 2)
    (hmgap : δ / 4 ≤ m - r)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hpriceR : p gR = r)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hpriceCap : ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v) ∪
        s.goodSetFin G hG (s.middleGoodSet G v), p g ≤ P) :
    (δ / 32) *
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v) ∪
          s.goodSetFin G hG (s.middleGoodSet G v), x i g * p g) ≤
      ((2 * ε) * P) *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have href : ∀ i ∈ I, 0 ≤ hzOptionSlack β μ r 1 := by
    intro i hi
    have hgood := (hdual i hi).2.2.2.1 gR
    rw [s.floorBuyerFin_referenceValue G hG v i gR hi hgR,
      hpriceR] at hgood
    simpa only [hzOptionSlack] using sub_nonneg.mpr hgood
  exact hzFloorTargetExpenditure_mul_switchGap_le
    ε δ P q m r β μ hε hδ hP hβ hqgap hmgap
    (s.marketValueFin G hG) x p hHZ I L M hdual href
    hpriceL hpriceM hpriceCap
    (fun i hi g hg => s.floorBuyerFin_lowValue G hG v i g hi hg)
    (fun i hi g hg => s.floorBuyerFin_middleValue G hG v i g hi hg)

end ThresholdMarketScale
end FairDivision.FE.Hardness
