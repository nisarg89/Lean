import FairDivision.Computation.Optimization.Prices.RegularizedDual
import FairDivision.Computation.Optimization.Duality.DualBoxOptimum

/-!
# Uniform regularization error

An exact integral primal-dual optimum in the common box bounds how far a
regularized boxed dual optimum can sit above the integral welfare optimum.
The error tends to zero with the regularization coefficient.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A boxed regularized minimizer has dual objective at most the exact
integral optimum plus a uniform `lam * C` error. -/
theorem regularizedDual_integral_gap {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (zreg : DualPoint n m)
    (hreg : ∀ w ∈ dualFeasibleBox v α (dualBoxRadius v),
      regularizedDualObjective lam zreg ≤ regularizedDualObjective lam w) :
    ∃ A : Allocation n m, IsBalanced A ∧
      balancedDualObjective zreg.1 zreg.2 ≤
        weightedWelfare v α (integralFractional A) +
          lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) := by
  obtain ⟨A, hA, zopt, hzopt, heq⟩ :=
    exists_optimum_in_dual_box hn hmn v α hα
  have hM : 0 ≤ dualBoxRadius v := by
    unfold dualBoxRadius
    linarith [valueL1Bound_nonneg v]
  have hbound : dualQuadraticPenalty zopt ≤
      (n + m : ℕ) * (dualBoxRadius v) ^ 2 :=
    dualQuadraticPenalty_le_box zopt (dualBoxRadius v) hM
      hzopt.1 hzopt.2.1
  have hgap := regularized_objective_gap
    (fun z : DualPoint n m => balancedDualObjective z.1 z.2)
    dualQuadraticPenalty lam
    ((n + m : ℕ) * (dualBoxRadius v) ^ 2)
    hlam dualQuadraticPenalty_nonneg zreg zopt
    (hreg zopt hzopt) hbound
  refine ⟨A, hA, ?_⟩
  rw [heq] at hgap
  linarith

end FairDivision.Optimization
