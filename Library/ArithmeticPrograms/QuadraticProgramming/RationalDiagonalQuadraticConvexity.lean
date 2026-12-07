import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticRealCut

/-!
# Convexity of a diagonal quadratic with rational coefficients

Combining an exact optimizer with a uniformly strict feasible point gives an
interior point for a nearby threshold sublevel set. This finite-sum Jensen
inequality is the objective half of that construction.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The finite diagonal quadratic lies below the chord between any two real
points when every quadratic coefficient is nonnegative. -/
theorem diagonalQuadraticRealObjective_convex_combo {d : ℕ}
    (q c : Fin d → ℚ) (x y : Fin d → ℝ) (θ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    diagonalQuadraticRealObjective q c
        (fun i => (1 - θ) * x i + θ * y i) ≤
      (1 - θ) * diagonalQuadraticRealObjective q c x +
        θ * diagonalQuadraticRealObjective q c y := by
  unfold diagonalQuadraticRealObjective
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hqi : (0 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hprod : 0 ≤ θ * (1 - θ) :=
    mul_nonneg hθ0 (sub_nonneg.mpr hθ1)
  have hnonneg : 0 ≤
      ((q i : ℝ) * (θ * (1 - θ))) * (x i - y i)^2 :=
    mul_nonneg (mul_nonneg hqi hprod) (sq_nonneg _)
  have hidentity :
      (1 - θ) * ((q i : ℝ) * (x i)^2 + (c i : ℝ) * x i) +
        θ * ((q i : ℝ) * (y i)^2 + (c i : ℝ) * y i) -
          ((q i : ℝ) * ((1 - θ) * x i + θ * y i)^2 +
            (c i : ℝ) * ((1 - θ) * x i + θ * y i)) =
        ((q i : ℝ) * (θ * (1 - θ))) * (x i - y i)^2 := by
    ring
  linarith

end FairDivision.Optimization
