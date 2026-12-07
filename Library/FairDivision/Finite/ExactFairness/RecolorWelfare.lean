import FairDivision.Finite.ExactFairness.RecoloredAllocations
import FairDivision.Computation.Optimization.Convexity.Welfare
import FairDivision.Finite.Fractional

/-!
# Welfare conservation under recoloring

Each item contributes once under each original allocation and once
under each new color. The two contributions are merely permuted.
-/

set_option autoImplicit false

namespace FairDivision

/-- Integral weighted welfare as a sum over items rather than agents. -/
theorem weightedWelfare_integral_sum_items {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A : Allocation n m) :
    Optimization.weightedWelfare v α (integralFractional A) =
      ∑ g : Fin m, α (A g) * v (A g) g := by
  classical
  calc
    _ = ∑ i : Fin n, ∑ g : Fin m,
        α i * (if A g = i then v i g else 0) := by
          unfold Optimization.weightedWelfare fractionalValue
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          by_cases h : A g = i
          · simp [integralFractional, h]
          · simp [integralFractional, h]
    _ = ∑ g : Fin m, ∑ i : Fin n,
        α i * (if A g = i then v i g else 0) := Finset.sum_comm
    _ = ∑ g : Fin m, α (A g) * v (A g) g := by
          apply Finset.sum_congr rfl
          intro g _
          simp

end FairDivision
