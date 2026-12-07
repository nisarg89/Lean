import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoAlternativeCrowding

/-!
# Actual Claim 1 three-group upper-buyer budget

Restricted HZ approximate best response, the actual reference-price floors,
and the upper-buyer demand-dual theorem give the approved-spending lower
bound. The role partition expresses it as high, middle, and upper-reference
payments, matching the two-alternative crowding contradiction.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual upper buyers place at least ninety percent of their
aggregate budget in the three named positive-value groups. -/
theorem upperBuyerFin_threeGroupExpenditure_ge_nineTenths_of_restrictedHZ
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
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g * x i g) := by
  have happroved :=
    s.upperBuyerFin_approvedExpenditure_ge_nineTenths_of_restrictedHZ
      G hG v ε rF rU hε hεhi x p hHZ hpriceF hpriceU
  rw [s.upperBuyerFin_approvedExpenditure_eq_three_groups G hG v p x]
    at happroved
  exact happroved

/-- Restricted-HZ approved spending and separate middle/reference caps give
Claim 1's high-price floor. The high-revenue cap and the two conditional
alternative estimates are stated separately to expose the remaining
market-accounting interfaces. -/
theorem upperBuyerFin_highPrice_ge_floorReference_of_threeGroupCaps
    (hG : G.IsAdmissible) (v : Fin n)
    (ε rF rU P Δ : ℝ)
    (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 100)
    (hrF : rF ≤ 21 / 10) (hΔ : 0 ≤ Δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceF : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceU : ∀ g ∈ s.goodSetFin G hG
      (s.upperReferenceGoodSet G v), p g = rU)
    (hhighRevenue :
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g) ≤
      (s.highGoods : ℝ) * P)
    (hmiddle : P < 2 * rF - Δ →
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) ≤ 100)
    (hreference : P < 2 * rF - Δ →
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g * x i g) ≤ 100) :
    2 * rF - Δ ≤ P := by
  have hbudget :=
    s.upperBuyerFin_threeGroupExpenditure_ge_nineTenths_of_restrictedHZ
      G hG v ε rF rU hε hεhi x p hHZ hpriceF hpriceU
  rw [s.upperBuyerSet_card G v] at hbudget
  set_option maxRecDepth 4096 in
    exact s.highPrice_ge_floorReference_switch_of_twoAlternatives
      G hG v rF P Δ
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v), p g * x i g)
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g * x i g)
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g * x i g)
      hrF hΔ hbudget hmiddle hreference hhighRevenue

end ThresholdMarketScale
end FairDivision.FE.Hardness
