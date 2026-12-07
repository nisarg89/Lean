import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessUniversalPriceQuantitative

/-!
# Revenue from the universal goods

The manuscript compares the common universal-good price with the
maximum agent spending. This file proves the matching-market accounting
identity and the resulting cardinality bound before inserting the
expanded market's `θkn` universal goods and `A ≤ 3kn` agents.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Unit column supply makes total spending equal the sum of good prices. -/
theorem totalMatchingSpending_eq_priceSum {A : ℕ}
    (x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : IsMatchingFractional x) :
    (∑ i : Fin A, matchingSpending p x i) = ∑ g : Fin A, p g := by
  classical
  calc
    (∑ i : Fin A, matchingSpending p x i) =
        ∑ g : Fin A, ∑ i : Fin A, x i g * p g := by
          simp only [matchingSpending]
          rw [Finset.sum_comm]
    _ = ∑ g : Fin A, p g := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.sum_mul, hx.2.2 g]
      ring

/-- Equal prices on a selected set of goods contribute their full
unit-supply revenue to the market's total spending. -/
theorem uniformGood_revenue_le_totalSpending {A : ℕ}
    (x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ g, 0 ≤ p g)
    (U : Finset (Fin A)) (P : ℝ)
    (hP : ∀ g ∈ U, p g = P) :
    (U.card : ℝ) * P ≤
      ∑ i : Fin A, matchingSpending p x i := by
  classical
  have hpriced : (∑ g ∈ U, p g) = (U.card : ℝ) * P := by
    calc
      (∑ g ∈ U, p g) = ∑ _g ∈ U, P := by
        apply Finset.sum_congr rfl
        intro g hg
        exact hP g hg
      _ = (U.card : ℝ) * P := by simp
  calc
    (U.card : ℝ) * P = ∑ g ∈ U, p g := hpriced.symm
    _ ≤ ∑ g : Fin A, p g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ U
      · intro g _ _
        exact hp g
    _ = ∑ i : Fin A, matchingSpending p x i :=
      (totalMatchingSpending_eq_priceSum x p hx).symm

/-- At most `A` agents each spend at most `bmax`. -/
theorem uniformGood_revenue_le_maxSpending {A : ℕ}
    (x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hx : IsMatchingFractional x) (hp : ∀ g, 0 ≤ p g)
    (U : Finset (Fin A)) (P bmax : ℝ)
    (hP : ∀ g ∈ U, p g = P)
    (hbmax : ∀ i, matchingSpending p x i ≤ bmax) :
    (U.card : ℝ) * P ≤ (A : ℝ) * bmax := by
  calc
    (U.card : ℝ) * P ≤
      ∑ i : Fin A, matchingSpending p x i :=
        uniformGood_revenue_le_totalSpending x p hx hp U P hP
    _ ≤ ∑ _i : Fin A, bmax := by
      apply Finset.sum_le_sum
      intro i _
      exact hbmax i
    _ = (A : ℝ) * bmax := by simp

end FairDivision.FE.Hardness
