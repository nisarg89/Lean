import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeUpperSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedPartition
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighSlack
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeSwitchDivision

/-!
# Claim 3 upper switch on the reference group alone

Middle-good payments by upper buyers already belong to the target
account `V`.  The only approved upper-buyer group outside `V` is the
upper-reference group.  The negative switch therefore needs a price
gap for that reference group alone.  This avoids the untenable demand
that the middle price simultaneously be `η`-close to `P/2` and at least
`P/2 + (U-L)/800`.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- A price gap on upper-reference goods bounds just the expenditure
outside the target account. -/
theorem upperBuyerFin_referenceExpenditure_mul_switchGap_le
    (hG : G.IsAdmissible) (v : Fin n)
    (gH : Fin (s.marketSize G))
    (hgH : gH ∈ s.goodSetFin G hG (s.highGoodSet G v))
    (ε δ P rU β μ : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hβ : 1 / 5 ≤ β) (hμ : μ = 0)
    (hgap : P / 2 + δ / 4 ≤ rU) (hcap : rU ≤ 3)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p)
    (hdual : ∀ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      IsHZDemandDualOptimal (s.marketValueFin G hG i) p β μ)
    (hpriceH : p gH = P)
    (hpriceU : ∀ g ∈
      s.goodSetFin G hG (s.upperReferenceGoodSet G v),
      p g = rU) :
    (δ / 20) *
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
          x i g * p g) ≤
      (6 * ε) *
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) := by
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let R := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  have hhigh : ∀ i ∈ I, 0 ≤ hzOptionSlack β μ P 1 := by
    intro i hi
    have hgood := (hdual i hi).2.2.2.1 gH
    rw [s.upperBuyerFin_highValue G hG v i gH hi hgH,
      hpriceH] at hgood
    simpa only [hzOptionSlack] using sub_nonneg.mpr hgood
  have hpriceGap : ∀ g ∈ R, P / 2 + δ / 4 ≤ p g := by
    intro g hg
    rw [hpriceU g hg]
    exact hgap
  have hpriceCap : ∀ g ∈ R, p g ≤ 3 := by
    intro g hg
    rw [hpriceU g hg]
    exact hcap
  have hvalue : ∀ i ∈ I, ∀ g ∈ R,
      s.marketValueFin G hG i g = 1 / 2 := by
    intro i hi g hg
    exact s.upperBuyerFin_referenceValue G hG v i g hi hg
  exact hzUpperAlternativeExpenditure_mul_switchGap_le
    ε δ P hε hδ (s.marketValueFin G hG) x p hHZ I R β μ
    hdual hβ hμ hhigh hpriceGap hpriceCap hvalue

/-- The approved upper-buyer payment is *exactly* target payment plus
upper-reference payment.  The middle group is included in target. -/
theorem upperBuyerFin_approved_eq_target_add_reference
    (hG : G.IsAdmissible) (v : Fin n)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g) =
      s.targetUpperPaymentFin G hG v x p +
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            p g * x i g) := by
  have happroved := s.upperBuyerFin_approvedExpenditure_eq_three_groups
    G hG v p x
  have htarget : s.targetUpperPaymentFin G hG v x p =
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
          p g * x i g) +
      (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
        ∑ g ∈ s.goodSetFin G hG (s.highGoodSet G v),
          p g * x i g) := by
    simp only [targetUpperPaymentFin, targetPaymentFin,
      s.middleTargetUpperPayers_eq_named G v,
      s.highTargetUpperPayersFin_eq_upperBuyerSetFin G v]
  rw [happroved, htarget]
  ring

/-- Approved-spending lower bound and the reference-only reduced-slack
estimate imply the precise target-account deficit bound. -/
theorem targetUpperPaymentFin_deficit_le_of_referenceSwitch
    (hG : G.IsAdmissible) (v : Fin n)
    (ε κ δ : ℝ) (hδ : 0 < δ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (happroved :
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) *
        (1 - 5 * ε) ≤
        ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g)
    (hswitch : s.decodeThreshold G hG p v < 1 - κ →
      (δ / 20) *
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            x i g * p g) ≤
          (6 * ε) *
            ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) :
    s.decodeThreshold G hG p v < 1 - κ →
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) -
        s.targetUpperPaymentFin G hG v x p ≤
          5 * ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε +
            (120 * ε *
              ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)) /
                δ := by
  intro hz
  let C : ℝ :=
    ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ)
  let R : ℝ :=
    ∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
        p g * x i g
  have hpart := s.upperBuyerFin_approved_eq_target_add_reference
    G hG v x p
  have hbudget : C * (1 - 5 * ε) ≤
      s.targetUpperPaymentFin G hG v x p + R := by
    exact happroved.trans (le_of_eq hpart)
  have halt : (δ / 20) * R ≤ (6 * ε) * C := by
    have h := hswitch hz
    have hsum :
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈ s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            x i g * p g) = R := by
      dsimp [R]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro g _
      ring
    rwa [hsum] at h
  exact upperTargetDeficit_le_of_switchGap
    C (s.targetUpperPaymentFin G hG v x p) R
    δ ε C hδ hbudget halt

end ThresholdMarketScale
end FairDivision.FE.Hardness
