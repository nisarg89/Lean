import FairDivision.Finite.ExactFairness.RecolorWelfare

/-!
# Weighted-welfare conservation for the two recolored allocations
-/

set_option autoImplicit false

namespace FairDivision

/-- The two color allocations preserve the total weighted welfare of
the two original allocations. -/
theorem recoloring_preserves_weightedWelfare {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (A B : Allocation n m) (C : Finset (CopyVertex m)) :
    Optimization.weightedWelfare v α (integralFractional A) +
      Optimization.weightedWelfare v α (integralFractional B) =
    Optimization.weightedWelfare v α
        (integralFractional (firstRecoloring A B C)) +
      Optimization.weightedWelfare v α
        (integralFractional (secondRecoloring A B C)) := by
  simp only [weightedWelfare_integral_sum_items, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases h : (g, false) ∈ C
  · simp [firstRecoloring, secondRecoloring, h]
  · simp [firstRecoloring, secondRecoloring, h, add_comm]

end FairDivision
