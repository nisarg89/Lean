import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSupportedCompletion

/-!
# Weighted row estimates under transportation correction

The source-market recovery bounds changes in a row's utility and
expenditure by its entrywise L1 change. This algebraic lemma keeps the
valuation or price upper bound explicit and is independent of the
expanded-market coding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A nonnegative row weight bounded by `M` changes its weighted sum by
at most `M` times the entrywise L1 distance. Either order of `y,z`
can be used for the two directions of the estimate. -/
theorem weightedSum_le_add_l1 {n : ℕ}
    (v y z : Fin n → ℝ) (M : ℝ)
    (hv0 : ∀ g, 0 ≤ v g) (hvM : ∀ g, v g ≤ M)
    (hM : 0 ≤ M) :
    (∑ g : Fin n, v g * y g) ≤
      (∑ g : Fin n, v g * z g) +
        M * (∑ g : Fin n, |y g - z g|) := by
  have hpoint (g : Fin n) :
      v g * y g ≤ v g * z g + M * |y g - z g| := by
    by_cases hdiff : 0 ≤ y g - z g
    · have hmul := mul_le_mul_of_nonneg_right (hvM g) hdiff
      rw [abs_of_nonneg hdiff]
      nlinarith
    · have hneg : y g - z g ≤ 0 :=
        le_of_lt (lt_of_not_ge hdiff)
      have hmul : v g * (y g - z g) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hv0 g) hneg
      have habs : 0 ≤ M * |y g - z g| :=
        mul_nonneg hM (abs_nonneg _)
      nlinarith
  calc
    (∑ g : Fin n, v g * y g) ≤
        ∑ g : Fin n, (v g * z g + M * |y g - z g|) := by
          apply Finset.sum_le_sum
          intro g _
          exact hpoint g
    _ = (∑ g : Fin n, v g * z g) +
        M * (∑ g : Fin n, |y g - z g|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The preceding row estimate can use an L1 bound over the whole
square allocation. This is the form needed for both recovered utility
and expenditure. -/
theorem weightedRow_le_add_totalL1 {n : ℕ}
    (v : Fin n → ℝ)
    (Y Z : Fin n → Fin n → ℝ) (M D : ℝ)
    (hv0 : ∀ g, 0 ≤ v g) (hvM : ∀ g, v g ≤ M)
    (hM : 0 ≤ M)
    (hL1 : (∑ i : Fin n, ∑ g : Fin n,
      |Z i g - Y i g|) ≤ D)
    (i : Fin n) :
    (∑ g : Fin n, v g * Z i g) ≤
      (∑ g : Fin n, v g * Y i g) + M * D := by
  have hrow :
      (∑ g : Fin n, |Z i g - Y i g|) ≤
        ∑ j : Fin n, ∑ g : Fin n, |Z j g - Y j g| :=
    Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg
        (fun g _ => abs_nonneg (Z j g - Y j g)))
      (Finset.mem_univ i)
  have hweighted := weightedSum_le_add_l1 v (Z i) (Y i) M
    hv0 hvM hM
  have hscaled := mul_le_mul_of_nonneg_left (hrow.trans hL1) hM
  linarith

end FairDivision.FE.Hardness
