import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticIntegerNormal

/-!
# Rational quadratic cuts retain every real sublevel point

The exact QP threshold set is considered inside a real Euclidean space by
Lax's ellipsoid geometry, even though the query center and cut normal are
rational/integer. This lemma proves retention without an approximation step.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.Optimization

/-- The real extension of a rational diagonal quadratic. -/
def diagonalQuadraticRealObjective {d : ℕ}
    (q c : Fin d → ℚ) (y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i)

theorem diagonalQuadraticReal_gradient_lower_bound {d : ℕ}
    (q c x : Fin d → ℚ) (y : Fin d → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    diagonalQuadraticRealObjective q c (fun i => (x i : ℝ)) +
      ∑ i : Fin d, (diagonalQuadraticGradient q c x i : ℝ) *
        (y i - (x i : ℝ)) ≤
      diagonalQuadraticRealObjective q c y := by
  simp only [diagonalQuadraticRealObjective, diagonalQuadraticGradient, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  change
    (∑ i : Fin d, ((q i : ℝ) * (x i : ℝ)^2 +
      (c i : ℝ) * (x i : ℝ))) +
      (∑ i : Fin d,
        ((2 : ℝ) * (q i : ℝ) * (x i : ℝ) + (c i : ℝ)) *
          (y i - (x i : ℝ))) ≤
        ∑ i : Fin d, ((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hqi : (0 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hsquare : 0 ≤ (q i : ℝ) * (y i - (x i : ℝ))^2 :=
    mul_nonneg hqi (sq_nonneg _)
  nlinarith

/-- The integerized rational gradient defines a strict central cut that
keeps every real point under the quadratic threshold. -/
theorem diagonalQuadraticIntegerNormal_retains_real_sublevel {d : ℕ}
    (q c x : Fin d → ℚ) (y : Fin d → ℝ) (t : ℚ)
    (hq : ∀ i, 0 ≤ q i)
    (hx : t < diagonalQuadraticObjective q c x)
    (hy : diagonalQuadraticRealObjective q c y ≤ (t : ℝ)) :
    ∑ i : Fin d, (diagonalQuadraticIntegerNormal q c x i : ℝ) *
      (y i - (x i : ℝ)) < 0 := by
  have hfirst := diagonalQuadraticReal_gradient_lower_bound q c x y hq
  have hbase : diagonalQuadraticRealObjective q c
      (fun i => (x i : ℝ)) =
      (diagonalQuadraticObjective q c x : ℝ) := by
    simp [diagonalQuadraticRealObjective, diagonalQuadraticObjective]
  have hxt : (t : ℝ) < (diagonalQuadraticObjective q c x : ℝ) := by
    exact_mod_cast hx
  have hgrad :
      (∑ i : Fin d, (diagonalQuadraticGradient q c x i : ℝ) *
        (y i - (x i : ℝ))) < 0 := by
    rw [hbase] at hfirst
    linarith
  have hcast (i : Fin d) :
      (diagonalQuadraticIntegerNormal q c x i : ℝ) =
        (diagonalQuadraticGradientDen q c x : ℝ) *
          (diagonalQuadraticGradient q c x i : ℝ) := by
    exact_mod_cast diagonalQuadraticIntegerNormal_cast q c x i
  have hscale :
      (∑ i : Fin d, (diagonalQuadraticIntegerNormal q c x i : ℝ) *
        (y i - (x i : ℝ))) =
      (diagonalQuadraticGradientDen q c x : ℝ) *
        ∑ i : Fin d, (diagonalQuadraticGradient q c x i : ℝ) *
          (y i - (x i : ℝ)) := by
    calc
      (∑ i : Fin d, (diagonalQuadraticIntegerNormal q c x i : ℝ) *
          (y i - (x i : ℝ))) =
          ∑ i : Fin d, (diagonalQuadraticGradientDen q c x : ℝ) *
            ((diagonalQuadraticGradient q c x i : ℝ) *
              (y i - (x i : ℝ))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcast i]
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hscale]
  exact mul_neg_of_pos_of_neg
    (by exact_mod_cast diagonalQuadraticGradientDen_pos q c x) hgrad

/-- A real feasible sublevel point forces the integer gradient normal to be
nonzero. This form matches the real-ball hypothesis of the ellipsoid proof. -/
theorem diagonalQuadraticIntegerNormal_ne_zero_of_real_sublevel {d : ℕ}
    (q c x : Fin d → ℚ) (y : Fin d → ℝ) (t : ℚ)
    (hq : ∀ i, 0 ≤ q i)
    (hx : t < diagonalQuadraticObjective q c x)
    (hy : diagonalQuadraticRealObjective q c y ≤ (t : ℝ)) :
    diagonalQuadraticIntegerNormal q c x ≠ 0 := by
  have hcut := diagonalQuadraticIntegerNormal_retains_real_sublevel
    q c x y t hq hx hy
  intro hzero
  have hz : ∀ i : Fin d, diagonalQuadraticIntegerNormal q c x i = 0 := by
    intro i
    simpa using congrFun hzero i
  simp [hz] at hcut

end FairDivision.Optimization
