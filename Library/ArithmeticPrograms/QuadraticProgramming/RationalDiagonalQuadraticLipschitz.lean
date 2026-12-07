import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticRealCut

/-!
# Coordinatewise Lipschitz bound for a diagonal quadratic

A ball retained by a QP threshold test needs a quantitative objective margin.
The exact per-coordinate bound below reduces that obligation to the box bounds
and the input coefficient sizes, without differentiability or asymptotic
notation. The eventual ellipsoid radius and RAM cost remain separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The change in a diagonal rational-coefficient quadratic is bounded by
coordinate displacements and the magnitudes of both endpoints. -/
theorem diagonalQuadraticRealObjective_abs_sub_le {d : ℕ}
    (q c : Fin d → ℚ) (x y : Fin d → ℝ) :
    |diagonalQuadraticRealObjective q c y -
      diagonalQuadraticRealObjective q c x| ≤
      ∑ i : Fin d,
        ((|(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)|) *
          |y i - x i|) := by
  have hsum :
      diagonalQuadraticRealObjective q c y -
          diagonalQuadraticRealObjective q c x =
        ∑ i : Fin d,
          (((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i) -
            ((q i : ℝ) * (x i)^2 + (c i : ℝ) * x i)) := by
    simp [diagonalQuadraticRealObjective, Finset.sum_sub_distrib]
  rw [hsum]
  calc
    |∑ i : Fin d,
        (((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i) -
          ((q i : ℝ) * (x i)^2 + (c i : ℝ) * x i))| ≤
      ∑ i : Fin d,
        |(((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i) -
          ((q i : ℝ) * (x i)^2 + (c i : ℝ) * x i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d,
        ((|(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)|) *
          |y i - x i|) := by
      apply Finset.sum_le_sum
      intro i _
      have hfactor :
          ((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i) -
              ((q i : ℝ) * (x i)^2 + (c i : ℝ) * x i) =
            ((q i : ℝ) * (y i + x i) + (c i : ℝ)) *
              (y i - x i) := by ring
      rw [hfactor, abs_mul]
      have hcoeff :
          |(q i : ℝ) * (y i + x i) + (c i : ℝ)| ≤
            |(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)| := by
        calc
          |(q i : ℝ) * (y i + x i) + (c i : ℝ)| ≤
              |(q i : ℝ) * (y i + x i)| + |(c i : ℝ)| :=
                abs_add_le _ _
          _ = |(q i : ℝ)| * |y i + x i| + |(c i : ℝ)| := by
                rw [abs_mul]
          _ ≤ |(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)| :=
            by
              have hm := mul_le_mul_of_nonneg_left
                (abs_add_le (y i) (x i)) (abs_nonneg (q i : ℝ))
              convert add_le_add_right hm |(c i : ℝ)| using 1 <;> ring
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

/-- A uniform coordinate box and displacement produce one explicit
Lipschitz constant for the whole finite-dimensional objective. -/
theorem diagonalQuadraticRealObjective_uniform_lipschitz {d : ℕ}
    (q c : Fin d → ℚ) (x y : Fin d → ℝ)
    (B Q C δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hx : ∀ i, |x i| ≤ B) (hy : ∀ i, |y i| ≤ B)
    (hq : ∀ i, |(q i : ℝ)| ≤ Q)
    (hc : ∀ i, |(c i : ℝ)| ≤ C)
    (hdist : ∀ i, |y i - x i| ≤ δ) :
    |diagonalQuadraticRealObjective q c y -
      diagonalQuadraticRealObjective q c x| ≤
      (d : ℝ) * ((Q * (2 * B) + C) * δ) := by
  have hbase := diagonalQuadraticRealObjective_abs_sub_le q c x y
  have hpoint (i : Fin d) :
      (|(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)|) *
          |y i - x i| ≤ (Q * (2 * B) + C) * δ := by
    have hsum : |y i| + |x i| ≤ 2 * B := by
      linarith [hy i, hx i]
    have hqnonneg : 0 ≤ Q := (abs_nonneg _).trans (hq i)
    have hcnonneg : 0 ≤ C := (abs_nonneg _).trans (hc i)
    have hcoef :
        |(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)| ≤
          Q * (2 * B) + C := by
      have hsnonneg : 0 ≤ |y i| + |x i| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      exact add_le_add
        ((mul_le_mul (hq i) hsum hsnonneg hqnonneg)) (hc i)
    have hcoefnonneg : 0 ≤ Q * (2 * B) + C :=
      add_nonneg (mul_nonneg hqnonneg (by linarith)) hcnonneg
    exact (mul_le_mul (hcoef) (hdist i) (abs_nonneg _) hcoefnonneg)
  calc
    |diagonalQuadraticRealObjective q c y -
      diagonalQuadraticRealObjective q c x| ≤
      ∑ i : Fin d,
        ((|(q i : ℝ)| * (|y i| + |x i|) + |(c i : ℝ)|) *
          |y i - x i|) := hbase
    _ ≤ ∑ _i : Fin d, ((Q * (2 * B) + C) * δ) := by
      apply Finset.sum_le_sum
      intro i _
      exact hpoint i
    _ = (d : ℝ) * ((Q * (2 * B) + C) * δ) := by simp

end FairDivision.Optimization
