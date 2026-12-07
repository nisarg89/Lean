import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeLocalPriceClosure
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeLocalImplications
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketSwitchTransfer
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeElementaryAccount

/-!
# Local threshold implication with the Claim 2 price windows installed

The two switch-spending hypotheses of the earlier conditional Claim 3
decoder are proved here from the actual market's sharp price windows and
common floor/upper demand duals.  The remaining hypotheses are the
actual target residual, wire-payment error, elementary budget bounds,
and final numerical inequalities.  They are stated explicitly so this
module cannot turn an unproved market estimate into a final theorem.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- Claim 3's two threshold implications at a vertex, with the price
switches proved by the named market argument.  `δS` is the width of the
strict price switch; `δR` is the separate residual error budget. -/
theorem localThresholdImplications_of_sharpPriceWindows
    (hG : G.IsAdmissible) (v : Fin n)
    (gR gH gM : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (hgM : gM ∈ s.goodSetFin G hG (s.middleGoodSet G v))
    (ε P q m rF rU Pcap βU μU βF μF η δR
      idealWire wireError : ℝ)
    (hε : 0 ≤ ε) (hPcap : 0 ≤ Pcap)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η)
    (hrF : rF ≤ (s.lowerEndpoint : ℝ) / 2 + η)
    (hrUWindow : (s.upperEndpoint : ℝ) / 2 - η ≤ rU)
    (hqLower : 3 / 4 ≤ q) (hmLower : 3 / 2 ≤ m)
    (hmCap : m ≤ 3)
    (hβF : 1 / 4 ≤ βF)
    (hβU : 1 / 5 ≤ βU) (hμU : μU = 0)
    (hmargin : 2 * δR < (1 : ℝ) / 200)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hP : P = s.highGroupMinimumPrice G hG p v)
    (hpriceR : p gR = rF)
    (hpriceH : p gH = P)
    (hpriceL : ∀ g ∈ s.goodSetFin G hG (s.lowGoodSet G v),
      p g = q)
    (hpriceM : ∀ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
      p g = m)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v), p g = rU)
    (hpriceFloorCap : ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v) ∪
        s.goodSetFin G hG (s.middleGoodSet G v), p g ≤ Pcap)
    (hrUCap : rU ≤ 3)
    (hdualF : ∀ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βF μF)
    (hdualU : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU)
    (hwire :
      |s.targetWirePaymentFin G hG v x p - idealWire| ≤ wireError)
    (hresidual :
      |(s.targetRevenueFin G hG v p -
          ((s.targetRolePayersFin G
            (fun r => r = .lower v)).card : ℝ) -
          ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) -
          idealWire) / 2 -
        ((∑ u ∈ G.inNeighbors v,
          s.decodeThreshold G hG p u) - 1 / 2)| ≤ δR)
    (hpositiveSmall :
      (64 * ε * Pcap *
        ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) /
          (((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε +
        wireError ≤ (1 : ℝ) / 200)
    (hnegativeSmall :
      5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
        (120 * ε *
          ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) /
            (((1 : ℝ) / 200) *
              ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) +
        6 * ((s.targetRolePayersFin G
          (fun r => r = .lower v)).card : ℝ) * ε +
        wireError ≤ (1 : ℝ) / 200) :
    s.LocalThresholdImplications G hG ((1 : ℝ) / 200) p v := by
  classical
  let δS : ℝ := ((1 : ℝ) / 200) *
    ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))
  let c : ℝ :=
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  have hδS : 0 < δS :=
    mul_pos (by norm_num) hgap
  have hswitch := s.claimThree_localSwitchSpending_of_sharpPriceWindows
    G hG v gR gH hgR hgH ε P q m rF rU Pcap βU μU βF μF η
    hε hPcap hη hqm hmP hrF hrUWindow hβF hβU hμU
    x p hHZ hP hpriceR hpriceH hpriceL hpriceM hpriceU
    hpriceFloorCap hrUCap hdualF hdualU
  dsimp only at hswitch
  have hfloorOff :
      (1 : ℝ) / 200 < s.decodeThreshold G hG p v →
        s.targetFloorPaymentFin G hG v x p ≤
          (64 * ε * Pcap *
            ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) /
              δS :=
    s.targetFloorPaymentFin_le_of_switchEstimate
      G hG v x p ((1 : ℝ) / 200) δS ε Pcap hδS hswitch.1
  have hupperOn :
      s.decodeThreshold G hG p v < 1 - (1 : ℝ) / 200 →
        c - s.targetUpperPaymentFin G hG v x p ≤
          5 * c * ε + (120 * ε * c) / δS := by
    simpa only [c] using
      (s.targetUpperPaymentFin_deficit_le_of_referenceSwitch
        G hG v ε ((1 : ℝ) / 200) δS hδS x p
        hswitch.2.2 hswitch.2.1)
  have hLprice : ∀ g ∈
      s.goodSetFin G hG (s.lowGoodSet G v),
      3 / 4 ≤ p g := by
    intro g hg
    rw [hpriceL g hg]
    exact hqLower
  have hMprice : ∀ g ∈
      s.goodSetFin G hG (s.middleGoodSet G v),
      3 / 2 ≤ p g := by
    intro g hg
    rw [hpriceM g hg]
    exact hmLower
  have hMcap : p gM ≤ 3 := by
    rw [hpriceM gM hgM]
    exact hmCap
  exact s.localThresholdImplications_of_claimThreeMarketBounds
    G hG v ((1 : ℝ) / 200) δR ε c idealWire wireError
    ((64 * ε * Pcap *
      ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) / δS)
    (5 * c * ε + (120 * ε * c) / δS)
    hε hmargin x p hHZ hLprice hMprice gM hgM hMcap
    hwire (by simpa only [c] using hresidual)
    (by simpa only [c] using
      s.targetUpperPaymentFin_sub_card_le_error G hG v ε x p hHZ)
    (s.targetFloorPaymentFin_nonneg G hG v ε x p hHZ)
    hfloorOff hupperOn
    (by simpa only [c, δS, add_assoc] using hpositiveSmall)
    (by simpa only [c, δS, add_assoc] using hnegativeSmall)

end ThresholdMarketScale
end FairDivision.FE.Hardness
