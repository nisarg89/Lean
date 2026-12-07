import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoUpperBudget
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoCheapLowPopulation
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoFloorMiddleCap
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleMargin

/-!
# Middle-good clearing contradiction in Claim 2's cheap-low branch

Upper buyers pay at most their row budgets, while the mixed lower links
and floor buyers each pay at most one on middle goods. The literal middle
supply at the Claim 1 price floor requires ten more units of revenue than
the upper-buyer count.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The role-restricted middle market cannot clear under the three
cheap-low population caps. -/
theorem middleTarget_no_cheapLow_of_namedCaps
    (hG : G.IsAdmissible) (v : Fin n)
    (ε m : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hmFloor : 2 - 1 / (2 * (s.k : ℝ)) ≤ m)
    (hlower :
      (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 1)
    (hfloor :
      (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 1)
    (hsmallUpper :
      (s.upperBuyers (G.outNeighbors v).card : ℝ) * ε ≤ 1) :
    False := by
  have hclear := s.middleTarget_revenue_eq_namedPayments
    G hG v ε m x p hHZ hpriceM
  have hmargin := s.middleGoods_revenue_ge_upperBuyers_add_ten
    G hG v m hmFloor
  have hupper := s.upperBuyer_middleExpenditure_le_namedBudgets
    G hG v ε x p hHZ
  have hupper' :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤
        (s.upperBuyers (G.outNeighbors v).card : ℝ) + 1 := by
    nlinarith [hupper, hsmallUpper]
  linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
