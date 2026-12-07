import Mathlib.Tactic

/-!
# Quantitative affine feasibility under coordinate perturbations

This elementary estimate supplies the linear-row half of a full-dimensional
ball inside a rational QP threshold set. The radius is expressed directly in
terms of strict slack and the row's coefficient one-norm.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Every point in a coordinate ball around a point with enough affine
slack remains on the same side of the affine row. -/
theorem affineRow_le_of_linf_ball {d : ℕ}
    (a x y : Fin d → ℝ) (b σ δ : ℝ)
    (hslack : (∑ i : Fin d, a i * x i) + σ ≤ b)
    (hradius : (∑ i : Fin d, |a i|) * δ ≤ σ)
    (hdist : ∀ i, |y i - x i| ≤ δ) :
    (∑ i : Fin d, a i * y i) ≤ b := by
  have hdelta :
      (∑ i : Fin d, a i * (y i - x i)) ≤
        (∑ i : Fin d, |a i|) * δ := by
    calc
      (∑ i : Fin d, a i * (y i - x i)) ≤
          ∑ i : Fin d, |a i| * δ := by
        apply Finset.sum_le_sum
        intro i _
        calc
          a i * (y i - x i) ≤ |a i * (y i - x i)| :=
            le_abs_self _
          _ = |a i| * |y i - x i| := abs_mul _ _
          _ ≤ |a i| * δ :=
            mul_le_mul_of_nonneg_left (hdist i) (abs_nonneg _)
      _ = (∑ i : Fin d, |a i|) * δ := by rw [Finset.sum_mul]
  have hsplit :
      (∑ i : Fin d, a i * y i) =
        (∑ i : Fin d, a i * x i) +
          ∑ i : Fin d, a i * (y i - x i) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  linarith

end FairDivision.Optimization
