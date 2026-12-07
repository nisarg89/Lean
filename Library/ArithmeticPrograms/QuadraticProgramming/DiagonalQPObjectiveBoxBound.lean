import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticRealCut

/-!
# A finite-coordinate magnitude bound for diagonal quadratics

The FE selected-price threshold construction needs one input-derived
objective budget for the feasible optimum and the strict interior point.
This estimate depends only on coordinate and coefficient boxes and the
number of variables.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Optimization

/-- Uniform coordinate and coefficient bounds give a direct absolute
bound on the real diagonal-quadratic objective. -/
theorem diagonalQuadraticRealObjective_abs_le_of_box {d : ℕ}
    (q c : Fin d → ℚ) (x : Fin d → ℝ)
    (B Q C : ℝ) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hx : ∀ i, |x i| ≤ B)
    (hq : ∀ i, |(q i : ℝ)| ≤ Q)
    (hc : ∀ i, |(c i : ℝ)| ≤ C) :
    |diagonalQuadraticRealObjective q c x| ≤
      (d : ℝ) * (Q * B^2 + C * B) := by
  let f : Fin d → ℝ :=
    fun i => (q i : ℝ) * (x i)^2 + (c i : ℝ) * x i
  have hterm (i : Fin d) :
      |f i| ≤ Q * B^2 + C * B := by
    have hsquare : |x i|^2 ≤ B^2 :=
      (sq_le_sq₀ (abs_nonneg _) hB).mpr (hx i)
    have hquad :
        |(q i : ℝ) * (x i)^2| ≤ Q * B^2 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hsquare hQ)
    have hlinear :
        |(c i : ℝ) * x i| ≤ C * B := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hx i) hC)
    exact (abs_add_le _ _).trans (add_le_add hquad hlinear)
  calc
    |diagonalQuadraticRealObjective q c x| =
        |∑ i : Fin d, f i| := rfl
    _ ≤ ∑ i : Fin d, |f i| :=
      Finset.abs_sum_le_sum_abs f Finset.univ
    _ ≤ ∑ _i : Fin d, (Q * B^2 + C * B) := by
      apply Finset.sum_le_sum
      intro i _
      exact hterm i
    _ = (d : ℝ) * (Q * B^2 + C * B) := by simp [mul_add]

end FairDivision.Optimization
