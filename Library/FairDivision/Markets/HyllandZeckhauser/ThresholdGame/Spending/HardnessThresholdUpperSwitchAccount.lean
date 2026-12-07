import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeUpperSwitch
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedPartition
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighSlack
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimThree.HardnessThresholdClaimThreeSwitchDivision

/-!
# Upper-buyer approved spending versus target-account spending

The Claim 3 target account keeps high and middle payments from upper
buyers. The approved spending also includes their upper-reference goods.
The reduced-slack alternative contains middle and upper-reference goods.
Thus target plus alternative exceeds approved spending by exactly the
nonnegative middle payment. This discharges a finite accounting premise
of the upper switch, independently of the price-gap comparison.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem upperBuyerFin_approved_le_target_add_alternative
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.upperApprovedGoodSet G hG v, p g * x i g) ≤
      s.targetUpperPaymentFin G hG v x p +
        (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
          ∑ g ∈
            s.goodSetFin G hG (s.middleGoodSet G v) ∪
              s.goodSetFin G hG (s.upperReferenceGoodSet G v),
            x i g * p g) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let R := s.goodSetFin G hG (s.upperReferenceGoodSet G v)
  let pay (J : Finset (Fin (s.marketSize G))) : ℝ :=
    ∑ i ∈ I, ∑ g ∈ J, p g * x i g
  have hMR : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro g hgM hgR
    exact (Finset.disjoint_left.mp
      (s.highMiddleGoodSetFin_disjoint_upperReferenceGoodSetFin
        G hG v)) (Finset.mem_union_right H hgM) hgR
  have hApproved :
      (∑ i ∈ I, ∑ g ∈ s.upperApprovedGoodSet G hG v,
        p g * x i g) = pay H + pay M + pay R := by
    simpa only [I, H, M, R, pay] using
      s.upperBuyerFin_approvedExpenditure_eq_three_groups
        G hG v p x
  have hTarget : s.targetUpperPaymentFin G hG v x p =
      pay M + pay H := by
    simp only [targetUpperPaymentFin, targetPaymentFin,
      s.middleTargetUpperPayers_eq_named G v,
      s.highTargetUpperPayersFin_eq_upperBuyerSetFin G v]
    rfl
  have hAlternative :
      (∑ i ∈ I, ∑ g ∈ M ∪ R, x i g * p g) =
        pay M + pay R := by
    calc
      (∑ i ∈ I, ∑ g ∈ M ∪ R, x i g * p g) =
          ∑ i ∈ I, ∑ g ∈ M ∪ R, p g * x i g := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro g hg
            ring
      _ = ∑ i ∈ I,
          ((∑ g ∈ M, p g * x i g) +
            (∑ g ∈ R, p g * x i g)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact Finset.sum_union hMR
      _ = pay M + pay R := by
        simp only [Finset.sum_add_distrib, pay]
  have hMiddle : 0 ≤ pay M := by
    dsimp [pay]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro g hg
    exact mul_nonneg (hHZ.2.1 g) (hHZ.1.1 i g)
  change (∑ i ∈ I, ∑ g ∈ s.upperApprovedGoodSet G hG v,
    p g * x i g) ≤
      s.targetUpperPaymentFin G hG v x p +
        (∑ i ∈ I, ∑ g ∈ M ∪ R, x i g * p g)
  rw [hApproved, hTarget, hAlternative]
  linarith

end ThresholdMarketScale
end FairDivision.FE.Hardness
