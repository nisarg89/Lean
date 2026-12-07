import FairDivision.Computation.Optimization.Convexity.ParametricDualBoxSelector
import FairDivision.Computation.Optimization.Convexity.SimplexWeights

/-!
# Manuscript-exact dual box for simplex weights

If every singleton value has magnitude at most `V`, the positive simplex
welfare weights lie in `[0,1]`. The continuous selected regularized dual
therefore lives in the common box of radius `4V+1`, exactly as in the FE
manuscript.

-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Continuous selected dual prices with the manuscript's singleton-value
radius `M₀=4V+1`. -/
theorem exists_continuous_simplex_dual_item_bound {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℝ)
    (V : ℝ) (hV : 0 ≤ V)
    (hitem : ∀ i g, |v i g| ≤ V)
    (rho lam : ℝ) (hrho : 0 < rho)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hlam : 0 < lam) :
    ∃ z : stdSimplex ℝ (Fin n) → DualPoint n m,
      Continuous z ∧
      ∀ w, z w ∈ dualFeasibleBox v (simplexWeights rho w)
          (dualBoxRadiusAt V) ∧
        ∀ u ∈ dualFeasibleBox v (simplexWeights rho w)
            (dualBoxRadiusAt V),
          regularizedDualObjective lam (z w) ≤
            regularizedDualObjective lam u := by
  have hweighted : ∀ (w : stdSimplex ℝ (Fin n)) i g,
      |simplexWeights rho w i * v i g| ≤ V := by
    intro w i g
    have hα := simplexWeights_bounds hn rho hrho hrhoUpper w i
    calc
      |simplexWeights rho w i * v i g| =
          simplexWeights rho w i * |v i g| := by
            rw [abs_mul, abs_of_nonneg (le_of_lt hα.1)]
      _ ≤ |v i g| := by
        nlinarith [mul_nonneg
          (sub_nonneg.mpr hα.2) (abs_nonneg (v i g))]
      _ ≤ V := hitem i g
  exact exists_continuous_regularized_dual_at v
    (simplexWeights rho) (fun i => simplexWeights_continuous rho i)
    V hV hweighted lam hlam

end FairDivision.Optimization
