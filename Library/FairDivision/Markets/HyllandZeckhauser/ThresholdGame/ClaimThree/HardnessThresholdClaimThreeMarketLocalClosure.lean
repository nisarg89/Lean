import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeActualResidualDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeReferenceSwitchWindows
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeCommonDualSelection
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneTwoEqualizedWindow
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoComparisonBudget

/-!
# Claim 3 local decoder with reference windows and common duals closed

This theorem obtains the two reference windows, all coarse price caps,
and both populations' common demand duals from the actual restricted-HZ
market.  It leaves the sharp Claim 2 comparisons, actual wire estimate,
and final numerical hierarchy explicit for their independent source
modules.  It does not add any assumption that a local threshold
implication already holds.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem localThresholdImplications_of_marketClaimTwoAndWire
    (hG : G.IsAdmissible) (v : Fin n)
    (gR gH gM : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (e ε P q m rF rU wireError : ℝ)
    (he : e ≤ 1 / 10000000) (hε : 0 < ε)
    (hεhi : ε ≤ 1 / 100)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hqm : |q - m / 2| ≤
      (s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hmP : |m - P / 2| ≤
      (s.referenceTolerance : ℝ) + 25000 * (s.k : ℝ) * ε)
    (hmargin :
      2 *
        (((s.lowGoods (G.outNeighbors v).card : ℝ) *
            (3 * ((s.referenceTolerance : ℝ) +
              25000 * (s.k : ℝ) * ε) / 2) +
          (s.middleGoods (G.outNeighbors v).card : ℝ) *
            ((s.referenceTolerance : ℝ) +
              25000 * (s.k : ℝ) * ε) +
          wireError) / 2 + 1 / 4000) < (1 : ℝ) / 200)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hP : P = s.highGroupMinimumPrice G hG p v)
    (hpriceF : ∀ g ∈
      s.goodSetFin G hG (s.floorReferenceGoodSet G v), p g = rF)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = rU)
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
              (s.highGroupMinimumPrice G hG p v)))| ≤ wireError)
    (hpositiveSmall :
      (64 * ε * 3 *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) /
          (((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε ≤
          (1 : ℝ) / 200)
    (hnegativeSmall :
      5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        (120 * ε *
          ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) /
            (((1 : ℝ) / 200) *
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε ≤
          (1 : ℝ) / 200) :
    s.LocalThresholdImplications G hG ((1 : ℝ) / 200) p v := by
  let η : ℝ := (s.referenceTolerance : ℝ) +
    25000 * (s.k : ℝ) * ε
  have hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000 :=
    s.comparisonTolerance_le_gap_div_tenThousand
      e ε he (le_of_lt hε) haccuracy
  have hrefs := s.referencePrices_switchWindows_of_uniform
    G hG v ε rF rU (le_of_lt hε) hεhi x p hHZ
    hpriceF hpriceU
  dsimp only at hrefs
  obtain ⟨βF, μF, βU, μU, hdualF, hβF, hdualU, hβU, hμU⟩ :=
    s.exists_claimThree_commonDemandDuals
      G hG v ε rF rU (le_of_lt hε) hεhi x p hHZ
      hpriceF hpriceU
  have hwindow := s.highGroupMinimumPrice_smallWindow_of_restrictedHZ
    G hG v e ε (by linarith : e ≤ 1 / 1000000)
    hε haccuracy x p hHZ
  have hPlo : (7 / 2 : ℝ) ≤ P := by
    rw [hP]
    exact hwindow.2.2.1
  have hPhi : P ≤ (22 / 5 : ℝ) := by
    rw [hP]
    exact hwindow.2.2.2
  exact s.localThresholdImplications_of_actualResidual_sharpPrices
    G hG v gR gH gM hgR hgH hgM
    e ε P q m rF rU βU μU βF μF η wireError
    (by linarith : e ≤ 1 / 1000000) hε haccuracy
    hPlo hPhi hrefs.2.2 hη (by simpa only [η] using hqm)
    (by simpa only [η] using hmP) hrefs.1 hrefs.2.1
    hβF hβU hμU
    (by simpa only [η] using hmargin)
    x p hHZ hP (hpriceF gR hgR)
    hpriceL hpriceM hpriceH hpriceU hdualF hdualU hwire
    hpositiveSmall hnegativeSmall

end ThresholdMarketScale
end FairDivision.FE.Hardness
