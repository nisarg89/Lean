import FairDivision.Finite.ExactFairness.RectangularIntegrality
import FairDivision.Basic

/-!
# Integral weighted-welfare optimum and positive support

Rectangular Birkhoff integrality upgrades the compact fractional optimum to
a balanced integral optimum. Positive weights then certify constrained fPO.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Every weighted welfare objective has a balanced integral maximizer
against all balanced fractional allocations. -/
theorem exists_weighted_integral_max {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
        weightedWelfare v w x ≤
          weightedWelfare v w (integralFractional A) := by
  obtain ⟨x, hx, hmax⟩ := exists_weighted_fractional_max hn v w
  obtain ⟨A, hA, hge⟩ :=
    exists_balanced_integral_welfare_ge hn v w x hx
  exact ⟨A, hA, fun y hy => (hmax y hy).trans hge⟩

/-- Any strictly positive weighted welfare objective has a balanced
integral optimum that is constrained fractionally Pareto optimal. -/
theorem exists_balanced_fpo_of_positive_weights {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) :
    ∃ A : Allocation n m, IsBalanced A ∧ IsConstrainedFPO v A := by
  obtain ⟨A, hA, hmax⟩ := exists_weighted_integral_max hn v w
  refine ⟨A, hA, constrainedFPO_of_weighted_max v A w hw ?_⟩
  intro x hx
  simpa only [weightedWelfare, fractionalValue_integral] using hmax x hx

end FairDivision.Optimization
