import ArithmeticPrograms.QuadraticProgramming.DiagonalQPThresholdBall

/-!
# A threshold ball from objective and row-slack budgets

A threshold at least `epsilon` above a feasible optimum has room for a small
move toward a strict feasible point and then a small coordinate ball. This
module packages the quantitative inequalities needed by the earlier
linear-plus-quadratic ball theorem. Choosing polynomial-bit parameters from
input magnitudes remains separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Explicit objective budgets imply the threshold premise of the
linear-plus-quadratic coordinate-ball theorem. -/
theorem diagonalQPThreshold_margin_budget {d : ℕ}
    (q c : Fin d → ℚ) (x z : Fin d → ℝ)
    (θ δ epsilon F B Q C T : ℝ)
    (hθ0 : 0 ≤ θ) (hF : 0 ≤ F)
    (hfx : |diagonalQuadraticRealObjective q c x| ≤ F)
    (hfz : |diagonalQuadraticRealObjective q c z| ≤ F)
    (hmove : 2 * F * θ ≤ epsilon / 2)
    (hperturb : (d : ℝ) * ((Q * (2 * B) + C) * δ) ≤ epsilon / 2)
    (hmargin : diagonalQuadraticRealObjective q c x + epsilon ≤ T) :
    (1 - θ) * diagonalQuadraticRealObjective q c x +
      θ * diagonalQuadraticRealObjective q c z +
        (d : ℝ) * ((Q * (2 * B) + C) * δ) ≤ T := by
  have hxlo := (abs_le.mp hfx).1
  have hxhi := (abs_le.mp hfx).2
  have hzhi := (abs_le.mp hfz).2
  nlinarith

/-- A feasible optimum, uniformly strict point, and separate objective and
perturbation budgets give a full coordinate ball below a larger threshold. -/
theorem diagonalQPThreshold_linf_ball_of_margin {R d : ℕ}
    (A : Matrix (Fin R) (Fin d) ℝ) (b : Fin R → ℝ)
    (q c : Fin d → ℚ) (x z y : Fin d → ℝ)
    (θ σ δ epsilon F B Q C T : ℝ)
    (hqnonneg : ∀ i, 0 ≤ q i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hF : 0 ≤ F)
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
    (hfx : |diagonalQuadraticRealObjective q c x| ≤ F)
    (hfz : |diagonalQuadraticRealObjective q c z| ≤ F)
    (hmove : 2 * F * θ ≤ epsilon / 2)
    (hperturb : (d : ℝ) * ((Q * (2 * B) + C) * δ) ≤ epsilon / 2)
    (hmargin : diagonalQuadraticRealObjective q c x + epsilon ≤ T) :
    (∀ row, (∑ i : Fin d, A row i * y i) ≤ b row) ∧
      diagonalQuadraticRealObjective q c y ≤ T := by
  exact diagonalQPThreshold_linf_ball A b q c x z y
    θ σ δ B Q C T hqnonneg hθ0 hθ1 hB hδ
    hxlin hzstrict hradius hcenterBox hyBox hqbound hcbound hdist
    (diagonalQPThreshold_margin_budget q c x z θ δ epsilon F B Q C T
      hθ0 hF hfx hfz hmove hperturb hmargin)

end FairDivision.Optimization
