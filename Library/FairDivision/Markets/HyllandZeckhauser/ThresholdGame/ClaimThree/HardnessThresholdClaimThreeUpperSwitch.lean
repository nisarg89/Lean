import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZClaimThreeUpperSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedSpending
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperTargetValue
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers

/-!
# Actual-market upper-buyer switch in Claim 3

The named upper-buyer population has an error-scale full-budget bound and
small expenditure on its half-value middle/reference alternatives when the
high target price is below the decoder switch.  Identifying the remainder
with the account's `V` is a finite disjoint-union step left to the target
account bridge.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Claim 3's sharp approved-spending bound for the actual upper buyers. -/
theorem upperBuyerFin_approvedExpenditure_ge_budgetMinusError
    (hG : G.IsAdmissible) (v : Fin n)
    (ε β μ : ℝ) (hε : 0 ≤ ε)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β) :
    ((s.upperBuyerSet G v).card : ℝ) * (1 - 5 * ε) ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g := by
  have hraw := hzPopulation_approvedExpenditure_ge_budgetMinusError
    ε hε (s.marketValueFin G hG) x p hHZ
    (s.buyerSetFin G (s.upperBuyerSet G v))
    (s.upperApprovedGoodSet G hG v) β μ hdual hμ hβ
    (fun i hi g hg => s.upperBuyerFin_zero_outsideApproved
      G hG v i g hi hg)
  rw [s.buyerSetFin_card G] at hraw
  exact hraw

/-- The actual middle and upper-reference groups are half-value options
for every local upper buyer; their price-gap estimate is the source of the
small alternative-payment term in the `V` switch. -/
theorem upperBuyerFin_alternativeExpenditure_mul_switchGap_le
    (hG : G.IsAdmissible) (v : Fin n)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (ε δ P β μ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hβ : 1 / 5 ≤ β) (hμ : μ = 0)
    (hpriceH : p gH = P)
    (hpriceGap : ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v) ∪
        s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          P / 2 + δ / 4 ≤ p g)
    (hpriceCap : ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v) ∪
        s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          p g ≤ 3) :
    (δ / 20) *
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v) ∪
          s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            x i g * p g) ≤
      (6 * ε) *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let S := s.goodSetFin G hG (s.middleGoodSet G v) ∪
    s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  have hhigh : ∀ i ∈ I, 0 ≤ hzOptionSlack β μ P 1 := by
    intro i hi
    have hgood := (hdual i hi).2.2.2.1 gH
    rw [s.upperBuyerFin_highValue G hG v i gH hi hgH,
      hpriceH] at hgood
    simpa only [hzOptionSlack] using sub_nonneg.mpr hgood
  have hvalue : ∀ i ∈ I, ∀ g ∈ S,
      s.marketValueFin G hG i g = 1 / 2 := by
    intro i hi g hg
    rcases Finset.mem_union.mp hg with hgM | hgU
    · exact s.upperBuyerFin_middleValue G hG v i g hi hgM
    · exact s.upperBuyerFin_referenceValue G hG v i g hi hgU
  exact hzUpperAlternativeExpenditure_mul_switchGap_le
    ε δ P hε hδ (s.marketValueFin G hG) x p hHZ I S β μ
    hdual hβ hμ hhigh hpriceGap hpriceCap hvalue

end ThresholdMarketScale
end FairDivision.FE.Hardness
