import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdFloorSwitchAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperSwitchAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeSwitchDivision

/-!
# Actual-market payment bounds from the two Claim 3 switch estimates

These are the two exact target-account implications required by the
conditional local decoder. They consume the named-market multiplicative
reduced-slack conclusions, rather than assuming an unidentified payment
term equals a market account. The Claim 1/2 price-gap proofs that produce
those multiplicative conclusions remain separate.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual floor account is small above the decoded high-price switch
once the named floor reduced-slack inequality is supplied. -/
theorem targetFloorPaymentFin_le_of_switchEstimate
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (κ δ ε P : ℝ) (hδ : 0 < δ)
    (hswitch : κ < s.decodeThreshold G hG p v →
      (δ / 32) *
        (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
          ∑ g ∈
            s.goodSetFin G hG (s.lowGoodSet G v) ∪
              s.goodSetFin G hG (s.middleGoodSet G v),
            x i g * p g) ≤
          (2 * ε) * P *
            ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) :
    κ < s.decodeThreshold G hG p v →
      s.targetFloorPaymentFin G hG v x p ≤
        (64 * ε * P *
          ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) / δ := by
  intro hz
  rw [s.targetFloorPaymentFin_eq_switchExpenditure G hG v x p]
  exact floorPayment_le_of_switchGap
    δ ε P
    ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)
    _ hδ (hswitch hz)

/-- The actual upper target-account deficit is small below the decoded
high-price switch, using the approved-spending lower bound and the
middle/reference reduced-slack estimate. -/
theorem targetUpperPaymentFin_deficit_le_of_switchEstimate
    (hG : G.IsAdmissible) (v : Fin n) (ε κ δ : ℝ)
    (hδ : 0 < δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (happroved :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) *
        (1 - 5 * ε) ≤
        ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g)
    (hswitch : s.decodeThreshold G hG p v < 1 - κ →
      (δ / 20) *
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈
            s.goodSetFin G hG (s.middleGoodSet G v) ∪
              s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            x i g * p g) ≤
          (6 * ε) *
            ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) :
    s.decodeThreshold G hG p v < 1 - κ →
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) -
        s.targetUpperPaymentFin G hG v x p ≤
          5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
            (120 * ε *
              ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) / δ := by
  intro hz
  have hcover := s.upperBuyerFin_approved_le_target_add_alternative
    G hG v ε x p hHZ
  have hbudget :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) *
        (1 - 5 * ε) ≤
        s.targetUpperPaymentFin G hG v x p +
          (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
            ∑ g ∈
              s.goodSetFin G hG (s.middleGoodSet G v) ∪
                s.goodSetFin G hG (s.upperReferenceGoodSet G v),
              x i g * p g) :=
    happroved.trans hcover
  exact upperTargetDeficit_le_of_switchGap
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
    (s.targetUpperPaymentFin G hG v x p)
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈
        s.goodSetFin G hG (s.middleGoodSet G v) ∪
          s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        x i g * p g)
    δ ε ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
    hδ hbudget (hswitch hz)

end ThresholdMarketScale
end FairDivision.FE.Hardness
