import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeElementaryAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Switches.HardnessThresholdActualIdealResidualMarket

/-!
# Actual Claim 3 residual in the named target-account coordinates

The ideal wire and revenue estimates have already been combined in
`targetResidual_actualIdealMarket_bound`.  This lemma changes its `b,c`
counts into the *literal* lower-role and upper-buyer populations in the
Claim 3 target account.  It removes a cardinality-identification premise
from the final local decoder.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem targetResidual_actualIdealMarket_namedCounts
    (hG : G.IsAdmissible) (v : Fin n)
    (e ε q m P E₁ E₂ wireError : ℝ)
    (he : e ≤ 1 / 1000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hP : P = s.highGroupMinimumPrice G hG p v)
    (hE₁ : |q - P / 4| ≤ E₁)
    (hE₂ : |m - P / 2| ≤ E₂)
    (hwire :
      |s.targetWirePaymentFin G hG v x p -
        ((∑ w ∈ G.outNeighbors v,
            ((s.wireMultiplicity : ℝ) -
              ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
                (s.highGroupMinimumPrice G hG p v)
                (s.highGroupMinimumPrice G hG p w))) +
          (∑ u ∈ G.inNeighbors v,
            ThresholdMarketScale.idealWireHighPayment (s.wireMultiplicity : ℝ)
              (s.highGroupMinimumPrice G hG p u)
              (s.highGroupMinimumPrice G hG p v)))| ≤ wireError) :
    |(s.targetRevenueFin G hG v p -
        ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) -
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) -
        s.targetWirePaymentFin G hG v x p) / 2 -
      ((∑ u ∈ G.inNeighbors v,
        s.decodeThreshold G hG p u) - 1 / 2)| ≤
      (((s.lowGoods (G.outNeighbors v).card : ℝ) * E₁ +
        (s.middleGoods (G.outNeighbors v).card : ℝ) * E₂) +
        wireError) / 2 + 1 / 4000 := by
  have h := s.targetResidual_actualIdealMarket_bound G hG v
    e ε q m P E₁ E₂ wireError he hε haccuracy x p hHZ
    hpriceL hpriceM hpriceH hP hE₁ hE₂ hwire
  rw [s.targetRolePayersFin_lower_card G v,
    s.buyerSetFin_card G, s.upperBuyerSet_card G v]
  exact h

end ThresholdMarketScale
end FairDivision.FE.Hardness
