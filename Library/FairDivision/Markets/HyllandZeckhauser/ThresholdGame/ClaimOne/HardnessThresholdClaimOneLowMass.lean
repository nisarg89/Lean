import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneLowCeiling

/-!
# Floor-buyer low mass above the floor switch

This applies the exact floor-buyer low-option slack identity to the actual
square-Fin market rows. The resulting aggregate quantity bound is the first
half of Claim 1's coarse low-price ceiling. The remaining bridge must turn
this into a low-expenditure bound and account for lower links, outgoing
wires, and unapproved spending.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- When `q` exceeds the floor switch by `Δ`, the floor buyers' total low
quantity is bounded by their common allocated-slack budget. -/
theorem floorBuyerFin_lowMass_of_priceGap
    (hG : G.IsAdmissible) (v : Fin n)
    (gR : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (ε r q β μ Δ : ℝ) (hε : 0 ≤ ε)
    (hΔ : 0 ≤ Δ) (hβmin : 1 / 4 ≤ β)
    (hgap : r / 2 + Δ ≤ q)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceR : p gR = r)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ) :
    (Δ / 4) *
        (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
          bundleMass x (s.goodSetFin G hG (s.lowGoodSet G v)) i) ≤
      (2 * ε) *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.floorBuyerSet G v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  apply hzPopulationMass_mul_slack_le_twoError
    ε (Δ / 4) hε (s.marketValueFin G hG) x p hHZ
    I L β μ hdual
  intro i hi g hg
  obtain ⟨hβ0, _, hμ, hgoods, _⟩ := hdual i hi
  have href := hgoods gR
  rw [s.floorBuyerFin_referenceValue G hG v i gR hi hgR,
    hpriceR] at href
  have href' : 0 ≤ hzOptionSlack β μ r 1 := by
    simpa only [hzOptionSlack] using sub_nonneg.mpr href
  have hlow := hzFloorLowSlack_ge_priceGap
    (1 / 2) q r β μ (by norm_num) (by norm_num) hμ href'
  have hβgap := mul_le_mul_of_nonneg_left
    (show Δ ≤ q - (1 / 2) * r by linarith) hβ0
  have hminGap := mul_le_mul_of_nonneg_right hβmin hΔ
  rw [s.floorBuyerFin_lowValue G hG v i g hi hg,
    hpriceL g hg]
  simpa only [hzOptionSlack] using
    (show Δ / 4 ≤ hzOptionSlack β μ q (1 / 2) by
      nlinarith [hminGap, hβgap, hlow])

end ThresholdMarketScale
end FairDivision.FE.Hardness
