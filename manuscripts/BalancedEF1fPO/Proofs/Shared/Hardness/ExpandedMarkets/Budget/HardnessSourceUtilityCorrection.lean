import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceDistanceBounds

/-!
# Source utility retained through column fill and row correction

The column-filling stages only add goods, so nonnegative source
utilities do not fall. The final support-preserving row correction
can lower one agent's utility by at most its entrywise L1 change when
values lie in `[0,1]`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's utility-loss estimate from the retained source
projection to the final doubly stochastic allocation. -/
theorem sourceUtility_retained_le_corrected_add_L1 {n : ℕ}
    (u Y Yfull Z : Fin n → Fin n → ℝ)
    (D : ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (hu1 : ∀ i g, u i g ≤ 1)
    (hmono : ∀ i g, Y i g ≤ Yfull i g)
    (hL1 : (∑ i : Fin n, ∑ g : Fin n,
      |Z i g - Yfull i g|) ≤ D)
    (i : Fin n) :
    (∑ g : Fin n, u i g * Y i g) ≤
      (∑ g : Fin n, u i g * Z i g) + D := by
  have hfill :
      (∑ g : Fin n, u i g * Y i g) ≤
        ∑ g : Fin n, u i g * Yfull i g := by
    apply Finset.sum_le_sum
    intro g _
    exact mul_le_mul_of_nonneg_left (hmono i g) (hu0 i g)
  have hcorrected := weightedRow_le_add_totalL1
    (u i) Z Yfull 1 D (hu0 i) (hu1 i)
    (by norm_num) (by simpa only [abs_sub_comm] using hL1) i
  linarith

end FairDivision.FE.Hardness
