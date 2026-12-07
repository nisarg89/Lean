import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing

/-!
# Upper-buyer middle expenditure from row budgets

In the cheap-low branch, upper buyers are the principal payers for
middle goods. Their aggregate payment is at most their population count
times the approximate HZ row budget.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem upperBuyer_middleExpenditure_le_namedBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ i ∈ s.buyerSetFin G (s.upperBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        p g * x i g) ≤
      (s.upperBuyers (G.outNeighbors v).card : ℝ) * (1 + ε) := by
  classical
  let I := s.buyerSetFin G (s.upperBuyerSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hrow (i : Fin (s.marketSize G)) (hi : i ∈ I) :
      (∑ g ∈ M, p g * x i g) ≤ 1 + ε := by
    calc
      (∑ g ∈ M, p g * x i g) =
          ∑ g ∈ M, x i g * p g := by
            apply Finset.sum_congr rfl
            intro g _
            ring
      _ ≤ ∑ g : Fin (s.marketSize G), x i g * p g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ M
        · intro g _ _
          exact mul_nonneg (hHZ.1.1 i g) (hHZ.2.1 g)
      _ = matchingSpending p x i := rfl
      _ ≤ 1 + ε := hHZ.2.2.2.1 i
  calc
    (∑ i ∈ I, ∑ g ∈ M, p g * x i g) ≤
        ∑ _i ∈ I, (1 + ε) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hrow i hi
    _ = (I.card : ℝ) * (1 + ε) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (s.upperBuyers (G.outNeighbors v).card : ℝ) * (1 + ε) := by
      rw [s.buyerSetFin_card G, s.upperBuyerSet_card G v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
