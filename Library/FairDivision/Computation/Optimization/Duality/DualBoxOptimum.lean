import FairDivision.Computation.Optimization.Duality.DualBox

/-!
# An exact optimum in the common dual box

The valuation-only bound dominates both the `2V` potential bound and the
`3V` price bound, leaving room for a strictly feasible interior point.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- At every unit-bounded nonnegative weight vector, the boxed dual
contains an exact optimum matching a balanced integral allocation. -/
theorem exists_optimum_in_dual_box {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1) :
    ∃ A : Allocation n m, IsBalanced A ∧
      ∃ z : DualPoint n m,
        z ∈ dualFeasibleBox v α (4 * valueL1Bound v + 1) ∧
        balancedDualObjective z.1 z.2 =
          weightedWelfare v α (integralFractional A) := by
  obtain ⟨A, hA, ξ, p, hd, heq, hξ, hp⟩ :=
    exists_uniform_bounded_dual_optimum hn hmn v α hα
  have hV := valueL1Bound_nonneg v
  refine ⟨A, hA, (ξ, p), ?_, heq⟩
  refine ⟨?_, ?_, hd⟩
  · intro i
    linarith [hξ i]
  · intro g
    linarith [hp g]

end FairDivision.Optimization
