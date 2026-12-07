import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoFloorMiddleCap

/-!
# Floor middle payment under a direct reference-price gap

The floor-buyer middle-payment estimate is naturally controlled by
`m−rF`. Claim 2's cheap-low branch supplies this gap from the direct
Claim 1 low/reference comparison. This wrapper reuses the existing
selected-slack proof with the nominal high price set to `2rF`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem floorBuyer_middleExpenditure_le_one_of_referenceGap
    (hG : G.IsAdmissible) (v : Fin n)
    (ε m rF β μ Γ : ℝ)
    (hε : 0 ≤ ε) (hrFhi : rF ≤ 21 / 10)
    (hΓ : Γ = m - rF) (hΓpos : 0 < Γ)
    (hβ : 1 / 4 ≤ β)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : ∀ g ∈ s.goodSetFin G hG
      (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG
      (s.middleGoodSet G v), p g = m)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hsmall :
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε ≤ 1 / 100)
    (hgap : 200 *
      (((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) * ε) ≤ Γ) :
    (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        x i g * p g) ≤ 1 := by
  have hΔ : Γ = m - (2 * rF) / 2 := by
    rw [hΓ]
    ring
  have hraw := s.floorBuyer_middleExpenditure_le_one_of_gap
    G hG v ε (2 * rF) m rF β μ Γ 0
    hε hrFhi (by linarith) hΔ hΓpos (by linarith) hβ
    x p hHZ hpriceR hpriceM hdual hsmall hgap
  exact hraw

end ThresholdMarketScale
end FairDivision.FE.Hardness
