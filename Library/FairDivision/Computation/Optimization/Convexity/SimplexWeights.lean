import FairDivision.Computation.Optimization.Prices.ContinuousRegularizedDual
import FairDivision.Computation.Topology.KKM

/-!
# Positive welfare weights on the simplex

A simplex point `w` gives the manuscript's positive welfare weights
`α_i(w) = ρ + (1 - nρ) w_i`, with `0 < ρ < 1/n`. These stay in `[0,1]`
and depend continuously on `w`, so they can parameterize the boxed dual.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Interior welfare weights associated with a simplex point. -/
def simplexWeights {n : ℕ} (rho : ℝ)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) : ℝ :=
  rho + (1 - (n : ℝ) * rho) * w.1 i

/-- Each weight is continuous on the simplex. -/
theorem simplexWeights_continuous {n : ℕ} (rho : ℝ) (i : Fin n) :
    Continuous (fun w : stdSimplex ℝ (Fin n) =>
      simplexWeights rho w i) := by
  unfold simplexWeights
  exact continuous_const.add
    (continuous_const.mul
      ((continuous_apply i).comp continuous_subtype_val))

/-- Coordinates of a simplex point lie in `[0,1]`. -/
theorem simplex_coordinate_bounds {n : ℕ}
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    0 ≤ w.1 i ∧ w.1 i ≤ 1 := by
  have hnon : 0 ≤ w.1 i := w.2.1 i
  refine ⟨hnon, ?_⟩
  calc
    w.1 i ≤ ∑ j : Fin n, w.1 j :=
      Finset.single_le_sum (fun j _ => w.2.1 j) (Finset.mem_univ i)
    _ = 1 := w.2.2

/-- The adjusted welfare weights are strictly positive and at most one. -/
theorem simplexWeights_bounds {n : ℕ}
    (hn : 0 < n) (rho : ℝ) (hrho : 0 < rho)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    0 < simplexWeights rho w i ∧ simplexWeights rho w i ≤ 1 := by
  obtain ⟨hwi0, hwi1⟩ := simplex_coordinate_bounds w i
  have hcoef : 0 ≤ 1 - (n : ℝ) * rho := by linarith
  have hnR : 1 ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hnrho : rho ≤ (n : ℝ) * rho := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnR) (le_of_lt hrho)]
  have hmul0 := mul_nonneg hcoef hwi0
  have hmul1 := mul_le_mul_of_nonneg_left hwi1 hcoef
  unfold simplexWeights
  constructor <;> linarith

/-- At a missing simplex coordinate, the corresponding welfare weight is
exactly the positive baseline `rho`. -/
theorem simplexWeights_of_zero {n : ℕ} (rho : ℝ)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n)
    (hi : w.1 i = 0) : simplexWeights rho w i = rho := by
  simp [simplexWeights, hi]

end FairDivision.Optimization
