import FairDivision.Computation.Optimization.Flow.IntegralOptimum
import Mathlib.Tactic

/-! Unit-weight social welfare and exact efficiency among all real feasible fractional allocations. -/
set_option autoImplicit false
namespace FairDivision.FE.FewItemsWelfare
open FairDivision.Optimization

/-- Sum of the utilities of the actual owner of each item. -/
def score {n m : ℕ} (v : Fin n → Fin m → ℚ) (A : Allocation n m) : ℚ :=
  ∑ g : Fin m, v (A g) g

/-- Summing the owner utilities is the unit-weight social welfare. -/
theorem score_cast_welfare {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    (score v A : ℝ) =
      ∑ i : Fin n, additiveValue (fun i g => (v i g : ℝ)) i (bundle A i) := by
  simp only [score, Rat.cast_sum, additiveValue, bundle, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp

/-- An integral welfare maximum dominates every balanced fractional
allocation by the existing rectangular-integrality theorem. -/
theorem score_max_fpo {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℚ) (A : Allocation n m)
    (hmax : ∀ B : Allocation n m, IsBalanced B → score v B ≤ score v A) :
    IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  apply constrainedFPO_of_weighted_max (fun i g => (v i g : ℝ)) A
    (fun _ => 1) (by intro i; norm_num)
  intro x hx
  obtain ⟨B, hB, hwelfare⟩ := exists_balanced_integral_welfare_ge hn
    (fun i g => (v i g : ℝ)) (fun _ => 1) x hx
  have hAB : (score v B : ℝ) ≤ (score v A : ℝ) := by
    exact_mod_cast hmax B hB
  rw [score_cast_welfare, score_cast_welfare] at hAB
  simp only [weightedWelfare, one_mul, fractionalValue_integral] at hwelfare
  simpa only [one_mul] using hwelfare.trans hAB

end FairDivision.FE.FewItemsWelfare
