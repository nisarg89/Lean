import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZLowerMixedDualOptimal
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowerNearBudget

/-!
# Common explicit mixed dual for named lower-link buyers

All lower-link buyers at one vertex have the same two valued good groups.
The two-group mixed bundle gives every one of them the same optimal dual
when the low group costs below one and the middle group above one.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The literal market rows satisfy the exact mixed-demand dual formulas. -/
theorem lowerBuyerFin_commonMixedDual
    (hG : G.IsAdmissible) (v : Fin n)
    (gL gM : Fin (s.marketSize G))
    (hgL : gL ∈ s.goodSetFin G hG (s.lowGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (q m : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hm1 : 1 < m) (hcheap : q < m / 2)
    (p : Fin (s.marketSize G) → ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v), p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v), p g = m) :
    ∀ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p
        (1 / (2 * (m - q)))
        ((m - 2 * q) / (2 * (m - q))) := by
  intro i hi
  have hDhalf : (1 / 2 : ℝ) ≤ m - q := by linarith
  exact hzLowerMixedDual_optimal (s.marketValueFin G hG i) p
    (s.goodSetFin G hG (s.lowGoodSet G v))
    (s.goodSetFin G hG (s.middleGoodSet G v))
    gL gM hgL hgM
    (s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v)
    q m hq0 hq1 hm1 hcheap hDhalf hp hpriceL hpriceM
    (fun g => s.lowerBuyerFin_value_eq_twoGroups G hG v i g hi)

end ThresholdMarketScale
end FairDivision.FE.Hardness
