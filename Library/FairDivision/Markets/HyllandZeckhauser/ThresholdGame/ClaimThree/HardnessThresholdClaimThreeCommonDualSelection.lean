import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorCommonDualBounds
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedFloor
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpendingComplete
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperCommonDual

/-!
# Common optimal demand duals for both Claim 3 buyer populations

The named floor and upper buyers have identical valuation rows within
each population.  Existing market lemmas construct one dual per
population and obtain the exact multiplier bounds used in Claim 3.
This module packages those witnesses without assuming them in a final
threshold-decoder endpoint.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem exists_claimThree_commonDemandDuals
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = rU) :
    ∃ βF μF βU μU : ℝ,
      (∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF) ∧
      1 / 4 ≤ βF ∧
      (∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU) ∧
      1 / 5 ≤ βU ∧ μU = 0 := by
  obtain ⟨βF, μF, hdualF, hβF, _⟩ :=
    s.exists_floorBuyerFin_commonDual_beta_mu_bounds
      G hG v ε rF hε hεhi x p hHZ hpriceF
  obtain ⟨βU, μU, hdualU⟩ :=
    s.exists_upperBuyerFin_commonDemandDual G hG v ε x p hHZ
  have hμU := s.upperBuyerCommonDual_mu_zero_of_referenceFloors
    G hG v ε rF rU βU μU hε hεhi x p hHZ
    hpriceF hpriceU hdualU
  have hβU := s.upperBuyerCommonDual_beta_ge_oneFifth
    G hG v ε rU βU μU hε hεhi x p hHZ
    hpriceU hdualU hμU
  exact ⟨βF, μF, βU, μU, hdualF, hβF, hdualU, hβU, hμU⟩

end ThresholdMarketScale
end FairDivision.FE.Hardness
