import FairDivision.Computation.Optimization.Duality.BalancedPolytope

/-!
# Attainment of weighted welfare on balanced fractional allocations

This proves the fractional primal program has an optimizer. The manuscript
also needs an integral optimizer of the same program, which requires a
transportation-polytope integrality theorem and remains separate.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Weighted additive welfare of a fractional allocation. -/
def weightedWelfare {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (w : Fin n → ℝ) (x : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i : Fin n, w i * fractionalValue v x i

/-- Weighted welfare is continuous in the finite allocation matrix. -/
theorem weightedWelfare_continuous {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    Continuous (weightedWelfare v w) := by
  unfold weightedWelfare fractionalValue
  fun_prop

/-- Every weighted welfare objective attains a maximum over the balanced
fractional feasible set when there is at least one agent. -/
theorem exists_weighted_fractional_max {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (w : Fin n → ℝ) :
    ∃ x : Fin n → Fin m → ℝ,
      IsBalancedFractional x ∧
        ∀ y : Fin n → Fin m → ℝ,
          IsBalancedFractional y →
            weightedWelfare v w y ≤ weightedWelfare v w x := by
  obtain ⟨x, hx, hmax⟩ :=
    (balancedFractionalSet_isCompact n m).exists_isMaxOn
      (balancedFractionalSet_nonempty n m hn)
      (weightedWelfare_continuous v w).continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

end FairDivision.Optimization
