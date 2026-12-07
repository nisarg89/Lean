import FairDivision.Computation.Optimization.Convexity.SimplexWeights
import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# Regularized prices over the weight simplex

This instantiates the generic continuous boxed-dual selector for the
manuscript's positive affine welfare weights on the standard simplex.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The regularized price-potential pair can be chosen continuously over
the simplex of welfare weights. -/
theorem exists_continuous_simplex_dual {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℝ)
    (rho lam : ℝ) (hrho : 0 < rho)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hlam : 0 < lam) :
    ∃ z : stdSimplex ℝ (Fin n) → DualPoint n m,
      Continuous z ∧
      ∀ w, z w ∈ dualFeasibleBox v (simplexWeights rho w)
        (dualBoxRadius v) ∧
        ∀ q ∈ dualFeasibleBox v (simplexWeights rho w)
            (dualBoxRadius v),
          regularizedDualObjective lam (z w) ≤
            regularizedDualObjective lam q := by
  exact exists_continuous_regularized_dual v
    (simplexWeights rho)
    (fun i => simplexWeights_continuous rho i)
    (fun w i =>
      let h := simplexWeights_bounds hn rho hrho hrhoUpper w i
      ⟨le_of_lt h.1, h.2⟩)
    lam hlam

end FairDivision.Optimization
