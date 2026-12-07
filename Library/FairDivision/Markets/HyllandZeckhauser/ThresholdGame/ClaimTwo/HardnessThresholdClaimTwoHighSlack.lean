import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighBuyerPayment
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperCommonDual
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperReferenceApprovers
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimOne.HardnessThresholdClaimOneHighCrowding
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperTargetValue

/-!
# Claim 2 high-option reduced slack from actual high-good purchases

The `≤9` incoming-wire bound and high-good clearing force actual upper
buyers to spend at least one half on high goods. Approximate optimality
then makes their common high-option reduced slack small. This module
keeps the price `P` in the error term; Claim 1's high-price upper window
must still be substituted to obtain a uniform `O(Kε)` constant.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The upper-buyer role filter used by high-good clearing is the named
upper-buyer population used by the common demand dual. -/
theorem highTargetUpperPayersFin_eq_upperBuyerSetFin (v : Fin n) :
    s.highTargetUpperPayersFin G v =
      s.buyerSetFin G (s.upperBuyerSet G v) := by
  classical
  ext i
  simp only [highTargetUpperPayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ((s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i).trans
    (s.mem_upperBuyerSet_iff_buyerRole G v _)).symm

/-- A positive aggregate high-good payment bounds the common optimal
upper-buyer high-option slack by the HZ complementary-slackness error. -/
theorem upperBuyer_highOptionSlack_le_of_positivePayment
    (hG : G.IsAdmissible) (v : Fin n)
    (ε P β μ : ℝ) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hpriceH : ∀ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
      p g = P)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hpositive : 1 / 2 ≤
      ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
          p g * x i g) :
    β * P + μ - 1 ≤
      4 * ε * P *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  have hI : I.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [I]
    rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]
    have hC := s.upperBuyerPopulation_ge_thousand G hG v
    omega
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [H]
    rw [s.goodSetFin_card G hG, s.highGoodSet_card G v]
    norm_num [highGoods]
  obtain ⟨i, hi⟩ := hI
  obtain ⟨gH, hgH⟩ := hH
  have hσ : 0 ≤ β * P + μ - 1 := by
    obtain ⟨_, _, _, hgoods, _⟩ := hdual i hi
    have h := hgoods gH
    rw [s.upperBuyerFin_highValue G hG v i gH hi hgH,
      hpriceH gH hgH] at h
    linarith
  have hslack : ∀ j ∈ I, ∀ g ∈ H,
      β * P + μ - 1 ≤
        β * p g + μ - s.marketValueFin G hG j g := by
    intro j hj g hg
    rw [s.upperBuyerFin_highValue G hG v j g hj hg,
      hpriceH g hg]
  have hcost := hzPopulationExpenditure_mul_slack_le_twoError_mul_price
    ε (β * P + μ - 1) P hε hσ hP
    (s.marketValueFin G hG) x p hHZ I H β μ hdual
    hslack (fun g hg => le_of_eq (hpriceH g hg))
  have hpos : (1 / 2 : ℝ) ≤
      ∑ j ∈ I, ∑ g ∈ H, x j g * p g := by
    dsimp [I, H]
    simpa only [mul_comm] using hpositive
  have hmul := mul_le_mul_of_nonneg_left hpos hσ
  nlinarith [hcost, hmul]

end ThresholdMarketScale
end FairDivision.FE.Hardness
