import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdUpperApprovedPartition
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoHighSlack
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Spending.HardnessThresholdLowApprovers

/-!
# Elementary actual-market accounts for Claim 3

The target upper-payment account is bounded by the restricted HZ row
budgets.  The floor-payment account is nonnegative.  Both statements
are finite sum arguments over the literal buyer and good groups; they
require no price-window assumptions.  The lower-role cardinality is
identified with the source market's `b` count for the residual bridge.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem targetRolePayersFin_lower_eq_lowerBuyerSetFin (v : Fin n) :
    s.targetRolePayersFin G (fun r => r = .lower v) =
      s.buyerSetFin G (s.lowerBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [s.mem_buyerSetFin_iff G (s.lowerBuyerSet G v) i]
  exact (s.mem_lowerBuyerSet_iff_buyerRole G v _).symm

theorem targetRolePayersFin_upper_eq_upperBuyerSetFin (v : Fin n) :
    s.targetRolePayersFin G (fun r => r = .upper v) =
      s.buyerSetFin G (s.upperBuyerSet G v) := by
  classical
  ext i
  simp only [targetRolePayersFin, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [s.mem_buyerSetFin_iff G (s.upperBuyerSet G v) i]
  exact (s.mem_upperBuyerSet_iff_buyerRole G v _).symm

theorem targetRolePayersFin_lower_card (v : Fin n) :
    (s.targetRolePayersFin G (fun r => r = .lower v)).card =
      s.lowerLinks (G.inNeighbors v).card := by
  rw [s.targetRolePayersFin_lower_eq_lowerBuyerSetFin G v,
    s.buyerSetFin_card G, s.lowerBuyerSet_card G v]

theorem targetUpperPaymentFin_le_namedBudgets
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    s.targetUpperPaymentFin G hG v x p ≤
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) *
        (1 + ε) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  let H := s.goodSetFin G hG (s.highGoodSet G v)
  have hdisj : Disjoint M H :=
    (s.highGoodSetFin_disjoint_middleGoodSetFin G hG v).symm
  have htarget : s.targetUpperPaymentFin G hG v x p =
      ∑ i ∈ I,
        ((∑ g ∈ M, p g * x i g) +
          (∑ g ∈ H, p g * x i g)) := by
    dsimp [targetUpperPaymentFin, targetPaymentFin]
    rw [s.targetRolePayersFin_upper_eq_upperBuyerSetFin G v,
      s.highTargetUpperPayersFin_eq_upperBuyerSetFin G v]
    exact (Finset.sum_add_distrib).symm
  have hrow (i : Fin (s.marketSize G)) :
      (∑ g ∈ M, p g * x i g) +
        (∑ g ∈ H, p g * x i g) ≤ 1 + ε := by
    have hsubset : (∑ g ∈ M ∪ H, p g * x i g) ≤
        ∑ g : Fin (s.marketSize G), p g * x i g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro g _ _
        exact mul_nonneg (hHZ.2.1 g) (hHZ.1.1 i g)
    rw [Finset.sum_union hdisj] at hsubset
    have hbudget := hHZ.2.2.2.1 i
    unfold matchingSpending at hbudget
    have hcost : (∑ g : Fin (s.marketSize G), p g * x i g) =
        (∑ g : Fin (s.marketSize G), x i g * p g) := by
      apply Finset.sum_congr rfl
      intro g _
      ring
    rw [hcost] at hsubset
    exact hsubset.trans hbudget
  have hsum :
      (∑ i ∈ I,
        ((∑ g ∈ M, p g * x i g) +
          (∑ g ∈ H, p g * x i g))) ≤
        (I.card : ℝ) * (1 + ε) := by
    calc
      _ ≤ ∑ _i ∈ I, (1 + ε) := by
        apply Finset.sum_le_sum
        intro i _
        exact hrow i
      _ = (I.card : ℝ) * (1 + ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [htarget]
  exact hsum

theorem targetUpperPaymentFin_sub_card_le_error
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    s.targetUpperPaymentFin G hG v x p -
      ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) ≤
        ((s.buyerSetFin G (s.upperBuyerSet G v)).card : ℝ) * ε := by
  have h := s.targetUpperPaymentFin_le_namedBudgets
    G hG v ε x p hHZ
  nlinarith

theorem targetFloorPaymentFin_nonneg
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    0 ≤ s.targetFloorPaymentFin G hG v x p := by
  unfold targetFloorPaymentFin targetPaymentFin
  apply add_nonneg <;> apply Finset.sum_nonneg <;>
    intro i _ <;> apply Finset.sum_nonneg <;> intro g _ <;>
      exact mul_nonneg (hHZ.2.1 g) (hHZ.1.1 i g)

end ThresholdMarketScale
end FairDivision.FE.Hardness
