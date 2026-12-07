import FairDivision.Computation.Optimization.Convexity.SmallParameters

/-!
# Preserving the KKM boundary margin while perturbations vanish

Once a positive baseline weight and one admissible score perturbation
have been chosen, every smaller nonnegative score perturbation satisfies
the same strict boundary margin. Thus the baseline can stay fixed through
the regularization limit.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem boundary_margin_of_smaller_eps
    (n : ℕ) (gamma rho V C eps eps₀ : ℝ)
    (hC : 0 ≤ C) (heps : eps ≤ eps₀)
    (hmargin :
      (n : ℝ) * (eps₀ * C + 2 * rho * V) <
        gamma * (1 / (n : ℝ) - rho) - 4 * rho * V) :
      (n : ℝ) * (eps * C + 2 * rho * V) <
        gamma * (1 / (n : ℝ) - rho) - 4 * rho * V := by
  have hprod : eps * C ≤ eps₀ * C :=
    mul_le_mul_of_nonneg_right heps hC
  calc
    (n : ℝ) * (eps * C + 2 * rho * V) ≤
        (n : ℝ) * (eps₀ * C + 2 * rho * V) :=
      mul_le_mul_of_nonneg_left (add_le_add hprod le_rfl) (Nat.cast_nonneg n)
    _ < _ := hmargin

end FairDivision.Optimization
