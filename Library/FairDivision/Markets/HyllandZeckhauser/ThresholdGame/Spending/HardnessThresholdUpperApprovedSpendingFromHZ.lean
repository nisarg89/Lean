import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperCommonDual
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpendingComplete

/-!
# Upper approved spending from the restricted HZ relation

This closes the demand-dual existence premise of the Claim 1 upper-buyer
spending step. The floor and upper-reference group-price identities remain
explicit, as required when the decoder passes to groupwise minimum prices.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- At a restricted approximate HZ answer with the named reference
prices equal within each group, upper buyers spend at least nine tenths of
their aggregate budgets on their three approved groups. -/
theorem upperBuyerFin_approvedExpenditure_ge_nineTenths_of_restrictedHZ
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU) :
    ((s.upperBuyerSet G v).card : ℝ) * (9 / 10) ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g := by
  obtain ⟨β, μ, hdual⟩ :=
    s.exists_upperBuyerFin_commonDemandDual G hG v ε x p hHZ
  exact s.upperBuyerFin_approvedExpenditure_ge_nineTenths_of_referenceBounds
    G hG v ε rF rU β μ hε hεhi x p hHZ hpriceF hpriceU hdual

end ThresholdMarketScale
end FairDivision.FE.Hardness
