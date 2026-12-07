import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQP
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerRationalShiftedLabel

/-!
# Rational selected-price QP feasibility at a simplex query

The current manuscript uses `M₀=4V+1` and queries only simplex weights.
The already compiled real simplex-weight bound gives `0<αᵢ≤1`; the exact
rational cast and singleton-value bound then make the manuscript's rational
midpoint a feasible QP point at every rational query.


-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- At a rational simplex query, each exact rational welfare weight lies
between zero and one. -/
theorem spernerRationalWeight_bounds_at_simplex {n : ℕ}
    (hn : 0 < n) (rho : ℚ) (hrho : 0 < rho)
    (hrhoUpper : (n : ℚ) * rho < 1)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i) (i : Fin n) :
    0 ≤ spernerRationalWeight n rho wq i ∧
      spernerRationalWeight n rho wq i ≤ 1 := by
  have hrhoReal : (0 : ℝ) < rho := by exact_mod_cast hrho
  have hrhoUpperReal : (n : ℝ) * (rho : ℝ) < 1 := by
    exact_mod_cast hrhoUpper
  have hreal := simplexWeights_bounds hn (rho : ℝ)
    hrhoReal hrhoUpperReal wr i
  have hcast := spernerRationalWeight_cast rho wq wr hw i
  constructor
  · have h : (0 : ℝ) ≤
        (spernerRationalWeight n rho wq i : ℝ) := by
      rw [hcast]
      exact le_of_lt hreal.1
    exact_mod_cast h
  · have h : (spernerRationalWeight n rho wq i : ℝ) ≤ 1 := by
      rw [hcast]
      exact hreal.2
    exact_mod_cast h

/-- The literal rational QP has a feasible point at every rational
simplex query, using the manuscript's `M₀=4V+1` box. -/
theorem spernerQPInteriorPoint_feasible_at_simplex {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ)
    (V rho : ℚ) (hV : 0 ≤ V)
    (hitem : ∀ i g, |v i g| ≤ V)
    (hrho : 0 < rho) (hrhoUpper : (n : ℚ) * rho < 1)
    (wq : Fin n → ℚ) (wr : stdSimplex ℝ (Fin n))
    (hw : ∀ i, (wq i : ℝ) = wr.1 i) :
    SpernerRationalQPFeasible v (spernerRationalWeight n rho wq)
      (4 * V + 1) (spernerQPInteriorPoint n m (4 * V + 1)) := by
  apply spernerQPInteriorPoint_feasible v
    (spernerRationalWeight n rho wq) V hV
  intro i g
  obtain ⟨hα0, hα1⟩ :=
    spernerRationalWeight_bounds_at_simplex hn rho hrho
      hrhoUpper wq wr hw i
  rw [abs_mul, abs_of_nonneg hα0]
  calc
    spernerRationalWeight n rho wq i * |v i g| ≤
        1 * |v i g| :=
      mul_le_mul_of_nonneg_right hα1 (abs_nonneg _)
    _ ≤ V := by simpa using hitem i g

/-- The same feasible midpoint stated directly for rational simplex
coordinates, as supplied by the compiled Kuhn grid query. -/
theorem spernerQPInteriorPoint_feasible_rational_simplex {n m : ℕ}
    (hn : 0 < n)
    (v : Fin n → Fin m → ℚ)
    (V rho : ℚ) (hV : 0 ≤ V)
    (hitem : ∀ i g, |v i g| ≤ V)
    (hrho : 0 < rho) (hrhoUpper : (n : ℚ) * rho < 1)
    (wq : Fin n → ℚ)
    (hw0 : ∀ i, 0 ≤ wq i)
    (hwsum : (∑ i : Fin n, wq i) = 1) :
    SpernerRationalQPFeasible v (spernerRationalWeight n rho wq)
      (4 * V + 1) (spernerQPInteriorPoint n m (4 * V + 1)) := by
  let wr : stdSimplex ℝ (Fin n) :=
    ⟨(fun i => (wq i : ℝ)), by
      constructor
      · intro i
        change (0 : ℝ) ≤ (wq i : ℝ)
        exact_mod_cast hw0 i
      · change (∑ i : Fin n, (wq i : ℝ)) = 1
        exact_mod_cast hwsum⟩
  exact spernerQPInteriorPoint_feasible_at_simplex
    hn v V rho hV hitem hrho hrhoUpper wq wr (by intro i; rfl)

end FairDivision.FE
