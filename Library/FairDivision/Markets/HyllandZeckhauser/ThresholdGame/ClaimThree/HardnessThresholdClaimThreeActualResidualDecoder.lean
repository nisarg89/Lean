import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeLocalPriceDecoder
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeNamedResidual
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeRoutinePriceBounds

/-!
# Claim 3 from the actual market residual and sharp price windows

The target-account decoder can use the *actual* wire payment as its
reference payment.  In that specialization its wire-account error is
zero, while the quantitative actual-to-ideal wire argument is already
inside `targetResidual_actualIdealMarket_namedCounts`.  The resulting
bound is exactly the manuscript's actual residual with one copy of the
wire error.  The named floor/upper switches and ordinary row budgets
are supplied by earlier lemmas.

The remaining explicit hypotheses are the Claim 1/2 sharp windows,
uniform role prices, common demand duals, the actual-to-ideal wire
estimate, and final numerical inequalities.  This theorem does not
claim that arbitrary restricted-HZ equilibria satisfy those inputs.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem localThresholdImplications_of_actualResidual_sharpPrices
    (hG : G.IsAdmissible) (v : Fin n)
    (gR gH gM : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (e ε P q m rF rU βU μU βF μF η wireError : ℝ)
    (he : e ≤ 1 / 1000000) (hε : 0 < ε)
    (haccuracy : ε ≤ e / (12 * (s.k : ℝ)) ^ 2)
    (hPlo : 7 / 2 ≤ P) (hPhi : P ≤ 22 / 5)
    (hrUCap : rU ≤ 3)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η)
    (hrF : rF ≤ (s.lowerEndpoint : ℝ) / 2 + η)
    (hrUWindow : (s.upperEndpoint : ℝ) / 2 - η ≤ rU)
    (hβF : 1 / 4 ≤ βF)
    (hβU : 1 / 5 ≤ βU) (hμU : μU = 0)
    (hmargin :
      2 *
        (((s.lowGoods (G.outNeighbors v).card : ℝ) * (3 * η / 2) +
          (s.middleGoods (G.outNeighbors v).card : ℝ) * η +
          wireError) / 2 + 1 / 4000) < (1 : ℝ) / 200)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hP : P = s.highGroupMinimumPrice G hG p v)
    (hpriceR : p gR = rF)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = rU)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF)
    (hdualU : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU)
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
  let δA : ℝ :=
    (((s.lowGoods (G.outNeighbors v).card : ℝ) * (3 * η / 2) +
      (s.middleGoods (G.outNeighbors v).card : ℝ) * η +
      wireError) / 2 + 1 / 4000)
  have hquarter : |q - P / 4| ≤ 3 * η / 2 :=
    quarterPrice_error_of_sharpClaimTwo q m P η hqm hmP
  have hresidual := s.targetResidual_actualIdealMarket_namedCounts
    G hG v e ε q m P (3 * η / 2) η wireError
    he hε haccuracy x p hHZ hpriceL hpriceM hpriceH hP
    hquarter hmP hwire
  have hbasic := s.lowMiddle_coarseBounds_of_sharpClaimTwo
    P q m η hPlo hPhi hη hqm hmP
  have hcaps := s.namedPriceCaps_of_sharpClaimTwo
    G hG v P q m rU η hPlo hPhi hη hqm hmP hrUCap
    p hpriceL hpriceM hpriceU
  have hzero :
      |s.targetWirePaymentFin G hG v x p -
        s.targetWirePaymentFin G hG v x p| ≤ (0 : ℝ) := by
    simp
  exact s.localThresholdImplications_of_sharpPriceWindows
    G hG v gR gH gM hgR hgH hgM
    ε P q m rF rU 3 βU μU βF μF η δA
    (s.targetWirePaymentFin G hG v x p) 0
    (le_of_lt hε) (by norm_num) hη hqm hmP hrF
    hrUWindow
    hbasic.1 hbasic.2.1 hbasic.2.2.2 hβF hβU hμU
    (by simpa only [δA] using hmargin)
    x p hHZ hP hpriceR (hpriceH gH hgH)
    hpriceL hpriceM hpriceU hcaps.2.2.1 hrUCap
    hdualF hdualU hzero
    (by simpa only [δA, add_assoc] using hresidual)
    (by simpa only [add_zero] using hpositiveSmall)
    (by simpa only [add_zero] using hnegativeSmall)

end ThresholdMarketScale
end FairDivision.FE.Hardness
