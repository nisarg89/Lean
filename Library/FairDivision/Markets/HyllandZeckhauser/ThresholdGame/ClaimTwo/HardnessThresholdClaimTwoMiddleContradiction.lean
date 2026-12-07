import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoLowerMiddleCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoUpperMiddleCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoFloorMiddleCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleMargin

/-!
# Claim 2 reverse middle-price contradiction in the named market

Actual restricted-HZ middle-good clearing is charged to exactly three
named populations. Lower links cannot spend beyond their row budgets;
positive middle-option slack makes the upper and floor populations each
spend at most one. The concrete middle-good supply/revenue margin then
contradicts clearing. The first theorem keeps the two selected-slack caps
as outputs, while the second instantiates their proofs with
explicit Claim 1 price windows and common demand duals.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Assemble actual clearing, the lower-link budget, and the two
selected-population caps. The count and error smallness are explicit
numerical consequences still to be discharged from the manuscript scale. -/
theorem middleTarget_no_strictGap_of_namedCaps
    (hG : G.IsAdmissible) (v : Fin n)
    (ε m : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hmFloor : 2 - 1 / (2 * (s.k : ℝ)) ≤ m)
    (hupper :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          x i g * p g) ≤ 1)
    (hfloor :
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          x i g * p g) ≤ 1)
    (hcount : (s.lowerLinks (G.inNeighbors v).card : ℝ) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ))
    (hsmall : (s.lowerLinks (G.inNeighbors v).card : ℝ) * ε ≤ 1) :
    False := by
  have hclear := s.middleTarget_revenue_eq_namedPayments
    G hG v ε m x p hHZ hpriceM
  have hmargin := s.middleGoods_revenue_ge_upperBuyers_add_ten
    G hG v m hmFloor
  have hlower := s.lowerBuyer_middleExpenditure_le_namedBudgets
    G hG v ε x p hHZ
  have hupper' :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 1 := by
    calc
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) =
          (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
            ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
              x i g * p g) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro g _
                ring
      _ ≤ 1 := hupper
  have hfloor' :
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 1 := by
    calc
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) =
          (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
            ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
              x i g * p g) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro g _
                ring
      _ ≤ 1 := hfloor
  exact hzClaimTwo_middleRevenue_contradiction
    (m * (s.middleGoods (G.outNeighbors v).card : ℝ))
    (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g)
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g)
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g)
    (s.lowerLinks (G.inNeighbors v).card : ℝ)
    (s.upperBuyers (G.outNeighbors v).card : ℝ)
    ε hclear hmargin hlower hupper' hfloor' hcount hsmall

/-- Supply the two named selected-slack caps from the upper and floor
common demand duals. This is the local reverse comparison, conditional
only on the stated Claim 1 windows, duals, and population error scale. -/
theorem middleTarget_no_strictGap_of_commonDuals
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P m rF βU μU βF μF Δ e : ℝ)
    (hε : 0 ≤ ε)
    (hPmax : P ≤ 21 / 5)
    (hrFhi : rF ≤ 21 / 10)
    (hPwindow : 2 * rF - e ≤ P)
    (hΔ : Δ = m - P / 2) (hΔpos : 0 < Δ)
    (he : e ≤ Δ)
    (hμU : μU = 0) (hβF : 1 / 4 ≤ βF)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g = P)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hdualU : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF)
    (hsmallU : ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100)
    (hgapU : 100 *
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε) ≤ Δ)
    (hsmallF : ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100)
    (hgapF : 200 *
      (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤ Δ)
    (hmFloor : 2 - 1 / (2 * (s.k : ℝ)) ≤ m)
    (hcount : (s.lowerLinks (G.inNeighbors v).card : ℝ) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ))
    (hsmallLower : (s.lowerLinks (G.inNeighbors v).card : ℝ) * ε ≤ 1) :
    False := by
  have hupper := s.upperBuyer_middleExpenditure_le_one_of_gap
    G hG v ε P m βU μU Δ hε hPmax hΔ hΔpos hμU
    x p hHZ hpriceH hpriceM hdualU hsmallU hgapU
  have hfloor := s.floorBuyer_middleExpenditure_le_one_of_gap
    G hG v ε P m rF βF μF Δ e hε hrFhi hPwindow
    hΔ hΔpos he hβF x p hHZ hpriceR hpriceM hdualF
    hsmallF hgapF
  exact s.middleTarget_no_strictGap_of_namedCaps G hG v ε m x p hHZ
    hpriceM hmFloor hupper hfloor hcount hsmallLower

end ThresholdMarketScale
end FairDivision.FE.Hardness
