import FairDivision.Computation.Optimization.Convexity.AffineLinfBall
import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticLipschitz
import ArithmeticPrograms.QuadraticProgramming.RationalDiagonalQuadraticConvexity

/-!
# A quantitative ball inside a diagonal-QP threshold set

A convex combination of a feasible optimizer and a uniformly strict feasible
point has a specified affine slack. The objective's finite-coordinate
Lipschitz bound then preserves a nearby quadratic threshold. This is the
geometric interior lemma needed before an ellipsoid iteration count can be
instantiated. It does not bound the encoding lengths of its parameters.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A coordinate ball around a convex combination stays inside both the
linear feasible region and the diagonal-quadratic sublevel set. -/
theorem diagonalQPThreshold_linf_ball {R d : ℕ}
    (A : Matrix (Fin R) (Fin d) ℝ) (b : Fin R → ℝ)
    (q c : Fin d → ℚ) (x z y : Fin d → ℝ)
    (θ σ δ B Q C T : ℝ)
    (hqnonneg : ∀ i, 0 ≤ q i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hxlin : ∀ row, (∑ i : Fin d, A row i * x i) ≤ b row)
    (hzstrict : ∀ row,
      (∑ i : Fin d, A row i * z i) + σ ≤ b row)
    (hradius : ∀ row,
      (∑ i : Fin d, |A row i|) * δ ≤ θ * σ)
    (hcenterBox : ∀ i, |(1 - θ) * x i + θ * z i| ≤ B)
    (hyBox : ∀ i, |y i| ≤ B)
    (hqbound : ∀ i, |(q i : ℝ)| ≤ Q)
    (hcbound : ∀ i, |(c i : ℝ)| ≤ C)
    (hdist : ∀ i, |y i - ((1 - θ) * x i + θ * z i)| ≤ δ)
    (hthreshold :
      (1 - θ) * diagonalQuadraticRealObjective q c x +
          θ * diagonalQuadraticRealObjective q c z +
            (d : ℝ) * ((Q * (2 * B) + C) * δ) ≤ T) :
    (∀ row, (∑ i : Fin d, A row i * y i) ≤ b row) ∧
      diagonalQuadraticRealObjective q c y ≤ T := by
  let center : Fin d → ℝ := fun i => (1 - θ) * x i + θ * z i
  have hcenterSlack (row : Fin R) :
      (∑ i : Fin d, A row i * center i) + θ * σ ≤ b row := by
    have hcenterRow :
        (∑ i : Fin d, A row i * center i) =
          (1 - θ) * (∑ i : Fin d, A row i * x i) +
            θ * (∑ i : Fin d, A row i * z i) := by
      calc
        (∑ i : Fin d, A row i * center i) =
            ∑ i : Fin d,
              ((1 - θ) * (A row i * x i) +
                θ * (A row i * z i)) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [center]
          ring
        _ = (1 - θ) * (∑ i : Fin d, A row i * x i) +
              θ * (∑ i : Fin d, A row i * z i) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hxlin row)
      (sub_nonneg.mpr hθ1)
    have h2 := mul_le_mul_of_nonneg_left (hzstrict row) hθ0
    rw [hcenterRow]
    nlinarith
  constructor
  · intro row
    exact affineRow_le_of_linf_ball (A row) center y
      (b row) (θ * σ) δ (hcenterSlack row) (hradius row)
      (by simpa only [center] using hdist)
  · have hconv := diagonalQuadraticRealObjective_convex_combo
      q c x z θ hqnonneg hθ0 hθ1
    have hlip := diagonalQuadraticRealObjective_uniform_lipschitz
      q c center y B Q C δ hB
      hδ (by simpa only [center] using hcenterBox) hyBox
      hqbound hcbound (by simpa only [center] using hdist)
    have hupper := (le_abs_self
      (diagonalQuadraticRealObjective q c y -
        diagonalQuadraticRealObjective q c center)).trans hlip
    dsimp [center] at hconv hupper
    linarith

end FairDivision.Optimization
