import FairDivision.Computation.Optimization.Duality.DualBoxLower
import FairDivision.Computation.Optimization.Duality.DualBoxOptimum
import FairDivision.Computation.Optimization.Prices.RegularizedSelection

/-!
# Quadratic regularization of the balanced dual

The squared-coordinate penalty is nonnegative, continuous, and uniformly
bounded on the common dual box. This module records the quantitative gap
input; unique minimization and continuous selection are separate proofs.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Squared Euclidean coordinate penalty for potentials and prices. -/
def dualQuadraticPenalty {n m : ℕ} (z : DualPoint n m) : ℝ :=
  (∑ i : Fin n, (z.1 i) ^ 2) +
    (∑ g : Fin m, (z.2 g) ^ 2)

/-- Objective of the boxed regularized dual. -/
def regularizedDualObjective {n m : ℕ}
    (lam : ℝ) (z : DualPoint n m) : ℝ :=
  balancedDualObjective z.1 z.2 + lam * dualQuadraticPenalty z

theorem dualQuadraticPenalty_nonneg {n m : ℕ}
    (z : DualPoint n m) : 0 ≤ dualQuadraticPenalty z := by
  unfold dualQuadraticPenalty
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · exact Finset.sum_nonneg (fun g _ => sq_nonneg _)

/-- The quadratic penalty is bounded uniformly on a coordinate box. -/
theorem dualQuadraticPenalty_le_box {n m : ℕ}
    (z : DualPoint n m) (M : ℝ) (hM : 0 ≤ M)
    (hξ : ∀ i, |z.1 i| ≤ M) (hp : ∀ g, |z.2 g| ≤ M) :
    dualQuadraticPenalty z ≤ (n + m : ℕ) * M ^ 2 := by
  have hξsum : (∑ i : Fin n, (z.1 i) ^ 2) ≤
      (n : ℝ) * M ^ 2 := by
    calc
      (∑ i : Fin n, (z.1 i) ^ 2) ≤
          ∑ i : Fin n, M ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hM] using hξ i)
      _ = (n : ℝ) * M ^ 2 := by simp
  have hpsum : (∑ g : Fin m, (z.2 g) ^ 2) ≤
      (m : ℝ) * M ^ 2 := by
    calc
      (∑ g : Fin m, (z.2 g) ^ 2) ≤
          ∑ g : Fin m, M ^ 2 := by
        apply Finset.sum_le_sum
        intro g _
        exact (sq_le_sq).mpr (by simpa [abs_of_nonneg hM] using hp g)
      _ = (m : ℝ) * M ^ 2 := by simp
  unfold dualQuadraticPenalty
  push_cast
  linarith

/-- The unregularized balanced dual objective is continuous in finite
potentials and prices. -/
theorem balancedDualObjective_continuous {n m : ℕ} :
    Continuous (fun z : DualPoint n m =>
      balancedDualObjective z.1 z.2) := by
  have hξ (i : Fin n) :
      Continuous (fun z : DualPoint n m => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hp (g : Fin m) :
      Continuous (fun z : DualPoint n m => z.2 g) :=
    (continuous_apply g).comp continuous_snd
  unfold balancedDualObjective
  apply Continuous.add
  · exact continuous_finsetSum _ (fun g _ => hp g)
  · apply continuous_finsetSum
    intro i _
    exact ((continuous_const.mul (hξ i)).add
      ((hξ i).max continuous_const))

theorem dualQuadraticPenalty_continuous {n m : ℕ} :
    Continuous (dualQuadraticPenalty : DualPoint n m → ℝ) := by
  have hξ (i : Fin n) :
      Continuous (fun z : DualPoint n m => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hp (g : Fin m) :
      Continuous (fun z : DualPoint n m => z.2 g) :=
    (continuous_apply g).comp continuous_snd
  unfold dualQuadraticPenalty
  apply Continuous.add
  · exact continuous_finsetSum _ (fun i _ => (hξ i).pow 2)
  · exact continuous_finsetSum _ (fun g _ => (hp g).pow 2)

/-- The regularized dual objective is continuous in the dual point. -/
theorem regularizedDualObjective_continuous {n m : ℕ} (lam : ℝ) :
    Continuous (regularizedDualObjective (n := n) (m := m) lam) := by
  unfold regularizedDualObjective
  exact balancedDualObjective_continuous.add
    (continuous_const.mul dualQuadraticPenalty_continuous)

end FairDivision.Optimization
