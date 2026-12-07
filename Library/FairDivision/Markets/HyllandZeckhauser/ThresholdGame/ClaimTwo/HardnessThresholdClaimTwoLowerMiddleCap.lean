import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.ClaimTwo.HardnessThresholdClaimTwoMiddleClearing

/-!
# Claim 2: named lower-link middle expenditure

Each lower-link buyer's payment on a subset of goods is at most her
restricted-HZ row budget. Summing over the actual lower-link role fiber
gives the exact `b_v(1+ε)` cap used in the reverse middle-price comparison.
No price-window or demand-dual premise is needed for this population.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

/-- The actual lower-link rows pay at most their aggregate approximate
budgets for the local middle goods. -/
theorem lowerBuyer_middleExpenditure_le_namedBudgets
    (hG : G.IsAdmissible) (v : Fin n)
    (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    (∑ i ∈ s.buyerSetFin G (s.lowerBuyerSet G v),
      ∑ g ∈ s.goodSetFin G hG (s.middleGoodSet G v),
        p g * x i g) ≤
      (s.lowerLinks (G.inNeighbors v).card : ℝ) * (1 + ε) := by
  classical
  rcases hHZ with ⟨hx, hp, _, hbudget, _, _⟩
  let I := s.buyerSetFin G (s.lowerBuyerSet G v)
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
          exact mul_nonneg (hx.1 i g) (hp g)
      _ = matchingSpending p x i := rfl
      _ ≤ 1 + ε := hbudget i
  calc
    (∑ i ∈ I, ∑ g ∈ M, p g * x i g) ≤
        ∑ _i ∈ I, (1 + ε) := by
          apply Finset.sum_le_sum
          intro i hi
          exact hrow i hi
    _ = (I.card : ℝ) * (1 + ε) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (s.lowerLinks (G.inNeighbors v).card : ℝ) * (1 + ε) := by
      rw [s.buyerSetFin_card G, s.lowerBuyerSet_card G v]

end ThresholdMarketScale
end FairDivision.FE.Hardness
