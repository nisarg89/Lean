import FairDivision.Computation.Optimization.Convexity.SimplexWeights

/-!
# Quantitative simplex weight bounds

A simplex has a coordinate at least `1/n`. The affine positive weights
therefore have one coordinate at least `1/n`, while every weight is at
least the baseline `rho`.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Some simplex coordinate is at least the uniform average. -/
theorem exists_simplex_coordinate_ge_inv {n : ℕ}
    (hn : 0 < n) (w : stdSimplex ℝ (Fin n)) :
    ∃ i : Fin n, (1 / (n : ℝ)) ≤ w.1 i := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra h
  push_neg at h
  have hlt : (∑ i : Fin n, w.1 i) <
      ∑ _i : Fin n, (1 / (n : ℝ)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact le_of_lt (h i)
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _, h ⟨0, hn⟩⟩
  have hconst : (∑ _i : Fin n, (1 / (n : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  rw [w.2.2, hconst] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

/-- Every adjusted weight exceeds the positive baseline. -/
theorem rho_le_simplexWeights {n : ℕ}
    (rho : ℝ) (hrhoUpper : (n : ℝ) * rho < 1)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    rho ≤ simplexWeights rho w i := by
  have hcoef : 0 ≤ 1 - (n : ℝ) * rho := by linarith
  unfold simplexWeights
  exact le_add_of_nonneg_right (mul_nonneg hcoef (w.2.1 i))

/-- A coordinate at least `1/n` yields a welfare weight at least `1/n`. -/
theorem inv_le_simplexWeights {n : ℕ}
    (hn : 0 < n) (rho : ℝ)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (w : stdSimplex ℝ (Fin n)) (i : Fin n)
    (hi : (1 / (n : ℝ)) ≤ w.1 i) :
    (1 / (n : ℝ)) ≤ simplexWeights rho w i := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoef : 0 ≤ 1 - (n : ℝ) * rho := by linarith
  have hmul := mul_le_mul_of_nonneg_left hi hcoef
  have heq : rho + (1 - (n : ℝ) * rho) * (1 / (n : ℝ)) =
      1 / (n : ℝ) := by
    field_simp
    ring
  unfold simplexWeights
  linarith

end FairDivision.Optimization
