import FairDivision.Computation.Optimization.Duality.DualSlack
import FairDivision.Basic

/-!
# Fractional Pareto optimality from an exact positive dual certificate

An integral balanced allocation meeting a feasible dual objective
maximizes positive weighted welfare over every balanced fractional
allocation, hence is constrained fractionally Pareto optimal.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem constrainedFPO_of_exact_positive_dual {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (hα : ∀ i, 0 < α i)
    (hd : DualFeasible v α ξ p)
    (heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A)) :
    IsConstrainedFPO v A := by
  apply constrainedFPO_of_weighted_max v A α hα
  intro x hx
  have h := weightedWelfare_le_balancedDual v α ξ p x hx hd
  rw [heq] at h
  simpa [weightedWelfare, fractionalValue_integral] using h

end FairDivision.Optimization
