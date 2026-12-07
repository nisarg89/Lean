import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoSwitchScale
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeFloorSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeUpperReferenceOnly

/-!
# The two local Claim 3 price switches in the actual market

This is the missing bridge from the sharp Claim 2 price windows to the
two *actual* floor/upper-buyer reduced-slack estimates.  It follows the
two branches of the threshold-source proof: above the decoded high-price switch,
the low and middle goods are unattractive to floor buyers; below it,
upper-reference goods are unattractive to upper buyers. Middle-good
payments already belong to the upper buyers’ target account, so the
negative switch needs no middle-good price gap.

The named sharp price comparisons, reference windows, price caps, and
common demand duals are kept explicit.  They are market estimates from
Claims 1 and 2, rather than facts about an arbitrary price vector.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- At a fixed vertex, the two clipped decoder branches yield the
manuscript's multiplicative floor/upper switch estimates.  The third
conclusion is the approved-spending estimate required to transfer the
upper switch into the target account. -/
theorem claimThree_localSwitchSpending_of_sharpPriceWindows
    (hG : G.IsAdmissible) (v : Fin n)
    (gR gH : Fin (s.marketSize G))
    (hgR : gR ∈ s.goodSetFin G hG (s.floorReferenceGoodSet G v))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (ε P q m rF rU Pcap βU μU βF μF η : ℝ)
    (hε : 0 ≤ ε) (hPcap : 0 ≤ Pcap)
    (hη : η ≤
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) / 10000)
    (hqm : |q - m / 2| ≤ η)
    (hmP : |m - P / 2| ≤ η)
    (hrF : rF ≤ (s.lowerEndpoint : ℝ) / 2 + η)
    (hrULower : (s.upperEndpoint : ℝ) / 2 - η ≤ rU)
    (hβF : 1 / 4 ≤ βF)
    (hβU : 1 / 5 ≤ βU) (hμU : μU = 0)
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
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p βU μU) :
    let δ : ℝ := ((1 : ℝ) / 200) *
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))
    (((1 : ℝ) / 200 < s.decodeThreshold G hG p v →
      (δ / 32) *
        (∑ i ∈ s.buyerSetFin G (s.floorBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.lowGoodSet G v) ∪
            s.goodSetFin G hG (s.middleGoodSet G v),
            x i g * p g) ≤
          (2 * ε) * Pcap *
            ((s.buyerSetFin G (s.floorBuyerSet G v)).card : ℝ)) ∧
      (s.decodeThreshold G hG p v < 1 - (1 : ℝ) / 200 →
        (δ / 20) *
          (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
            ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
              x i g * p g) ≤
            (6 * ε) *
              ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) ∧
      (((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) *
          (1 - 5 * ε) ≤
        ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g)) := by
  classical
  dsimp only
  have hgap : (0 : ℝ) <
      (s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ) := by
    exact_mod_cast s.endpointGap_pos
  have hδ : (0 : ℝ) ≤ ((1 : ℝ) / 200) *
      ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)) :=
    le_of_lt (mul_pos (by norm_num) hgap)
  constructor
  · intro hz
    have hclip : (1 : ℝ) / 200 <
        clipUnit ((P - (s.lowerEndpoint : ℝ)) /
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) := by
      change (1 : ℝ) / 200 <
        clipUnit ((s.highGroupMinimumPrice G hG p v -
          (s.lowerEndpoint : ℝ)) /
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) at hz
      rwa [hP]
    have hprices := floorSwitchGaps_of_sharpClaimTwo
      (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
      P q m rF η hgap hη hclip hqm hmP hrF
    exact s.floorBuyerFin_targetExpenditure_mul_switchGap_le
      G hG v gR hgR ε
      (((1 : ℝ) / 200) *
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
      Pcap q m rF βF μF hε hδ hPcap hβF
      hprices.1 hprices.2 x p hHZ hdualF hpriceR
      hpriceL hpriceM hpriceFloorCap
  constructor
  · intro hz
    have hclip : clipUnit ((P - (s.lowerEndpoint : ℝ)) /
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) <
          1 - (1 : ℝ) / 200 := by
      change clipUnit ((s.highGroupMinimumPrice G hG p v -
        (s.lowerEndpoint : ℝ)) /
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) <
          1 - (1 : ℝ) / 200 at hz
      rwa [hP]
    have hηsmall : η ≤
        (((1 : ℝ) / 200) *
          ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) / 4 := by
      nlinarith [hη, hgap]
    have hbase :
        ((s.upperEndpoint : ℝ) -
          ((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) / 2 +
          (((1 : ℝ) / 200) *
            ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ))) / 4 ≤
          rU := by
      nlinarith [hrULower, hηsmall]
    have hpriceGap := alternativePriceGap_of_lowSwitch
      (s.lowerEndpoint : ℝ) (s.upperEndpoint : ℝ)
      P rU ((1 : ℝ) / 200)
      (((1 : ℝ) / 200) *
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
      hgap (by norm_num) hclip hbase
    exact s.upperBuyerFin_referenceExpenditure_mul_switchGap_le
      G hG v gH hgH ε
      (((1 : ℝ) / 200) *
        ((s.upperEndpoint : ℝ) - (s.lowerEndpoint : ℝ)))
      P rU βU μU hε hδ hβU hμU hpriceGap hrUCap
      x p hHZ hdualU hpriceH hpriceU
  · have happroved :=
      s.upperBuyerFin_approvedExpenditure_ge_budgetMinusError
        G hG v ε βU μU hε x p hHZ hdualU hμU hβU
    rw [s.buyerSetFin_card G]
    exact happroved

end ThresholdMarketScale
end FairDivision.FE.Hardness
