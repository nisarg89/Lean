import FairDivision.Computation.Optimization.Prices.FairnessResidual
import FairDivision.Computation.Optimization.Convexity.SimplexWeights

/-!
# Fairness flows and divergence labels

At a simplex weight, each ordered pair of distinct agents carries the
nonnegative flow from the manuscript's capped fairness residual. An agent's
label is outgoing minus incoming flow. For a fixed allocation these labels
are continuous in the simplex point and sum to zero.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Nonnegative flow from observer `i` toward target `j`. -/
noncomputable def fairnessFlow {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i j : Fin n) : ℝ :=
  if i = j then 0 else
    max (simplexWeights rho w i * fairnessResidual hn hmn v A i j +
      gamma * (simplexWeights rho w j - simplexWeights rho w i)) 0

theorem fairnessFlow_nonneg {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i j : Fin n) :
    0 ≤ fairnessFlow hn hmn v rho gamma A w i j := by
  unfold fairnessFlow
  split_ifs
  · exact le_refl 0
  · exact le_max_right _ _

/-- Outgoing minus incoming fairness flow. -/
noncomputable def fairnessDivergence {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ)
    (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) : ℝ :=
  (∑ j : Fin n, fairnessFlow hn hmn v rho gamma A w i j) -
    (∑ j : Fin n, fairnessFlow hn hmn v rho gamma A w j i)

/-- Fixed-allocation flow varies continuously in the weights. -/
theorem fairnessFlow_continuous {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (A : BalancedAllocation n m)
    (i j : Fin n) :
    Continuous (fun w : stdSimplex ℝ (Fin n) =>
      fairnessFlow hn hmn v rho gamma A w i j) := by
  by_cases hij : i = j
  · simp only [fairnessFlow, hij, ite_true]
    exact continuous_const
  · simp only [fairnessFlow, hij, ite_false]
    exact (((simplexWeights_continuous rho i).mul continuous_const).add
      (continuous_const.mul
        ((simplexWeights_continuous rho j).sub
          (simplexWeights_continuous rho i)))).max continuous_const

/-- Fixed-allocation divergence varies continuously in the weights. -/
theorem fairnessDivergence_continuous {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (A : BalancedAllocation n m)
    (i : Fin n) :
    Continuous (fun w : stdSimplex ℝ (Fin n) =>
      fairnessDivergence hn hmn v rho gamma A w i) := by
  unfold fairnessDivergence
  exact (continuous_finsetSum _
    (fun j _ => fairnessFlow_continuous hn hmn v rho gamma A i j)).sub
    (continuous_finsetSum _
      (fun j _ => fairnessFlow_continuous hn hmn v rho gamma A j i))

/-- Total divergence is zero because every flow is counted once in each
direction of the balance sheet. -/
theorem sum_fairnessDivergence_eq_zero {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (A : BalancedAllocation n m)
    (w : stdSimplex ℝ (Fin n)) :
    (∑ i : Fin n, fairnessDivergence hn hmn v rho gamma A w i) = 0 := by
  unfold fairnessDivergence
  rw [Finset.sum_sub_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        fairnessFlow hn hmn v rho gamma A w j i) =
      (∑ i : Fin n, ∑ j : Fin n,
        fairnessFlow hn hmn v rho gamma A w i j) := by
    rw [Finset.sum_comm]
  rw [hswap]
  ring

end FairDivision.Optimization
