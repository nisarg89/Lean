import FairDivision.Computation.Optimization.Convexity.BoundaryPositive
import FairDivision.Computation.Optimization.Convexity.SimplexRegularizedDual

/-!
# Common KKM point with a witness for every agent

For parameters satisfying the explicit boundary margin, a continuous
regularized dual price selector yields closed KKM labels. The boundary
flow estimate gives the face condition, so every agent obtains a
minimum-divergence score-maximizer at one common simplex point.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The KKM selection step of the mixed-manna existence proof, with the
small-parameter condition stated as its explicit numerical inequality. -/
theorem exists_kkm_common_witnesses {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps lam : ℝ)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (heps : 0 ≤ eps) (hlam : 0 < lam)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hmargin :
      (n : ℝ) *
        (eps * pricePrefixBound n m (dualBoxRadius v) +
          2 * rho * valueL1Bound v) <
      gamma * (1 / (n : ℝ) - rho) -
        4 * rho * valueL1Bound v) :
    ∃ z : stdSimplex ℝ (Fin n) → DualPoint n m,
      Continuous z ∧
      ∃ w : stdSimplex ℝ (Fin n),
        (z w ∈ dualFeasibleBox v (simplexWeights rho w)
          (dualBoxRadius v)) ∧
        (∀ q ∈ dualFeasibleBox v (simplexWeights rho w)
            (dualBoxRadius v),
          regularizedDualObjective lam (z w) ≤
            regularizedDualObjective lam q) ∧
        ∀ i : Fin n, ∃ A : BalancedAllocation n m,
          IsScoreMax v (simplexWeights rho w) (z w).2 eps A.1 ∧
            ∀ k : Fin n,
              fairnessDivergence hn hmn v rho gamma A w i ≤
                fairnessDivergence hn hmn v rho gamma A w k := by
  obtain ⟨z, hzcont, hz⟩ :=
    exists_continuous_simplex_dual hn v rho lam
      hrho hrhoUpper hlam
  have hface := kkmFace_of_margin hn hmn v rho gamma eps
    (le_of_lt hrho) (le_of_lt hgamma) hrhoUpper heps z
    (fun w => (hz w).1) hmargin
  obtain ⟨w, hw⟩ :=
    exists_common_kkm_witnesses hn hmn v rho gamma eps z hzcont hface
  exact ⟨z, hzcont, w, (hz w).1, (hz w).2, hw⟩

end FairDivision.Optimization
