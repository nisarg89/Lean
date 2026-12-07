import FairDivision.Computation.Optimization.Duality.ExactDualFPO

/-!
# A finite tight-edge certificate for constrained fractional efficiency

For a balanced integral allocation, a feasible price/potential dual is exact
when every assigned edge is tight and each row potential has the sign dictated
by whether the row contains the optional extra item. Positive weights then
certify constrained fractional Pareto optimality. This packages the existing
dual-gap decomposition into a directly checkable witness condition.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- A balanced allocation with a positive, feasible dual, tight assigned
edges, and complementary row signs is constrained fractionally Pareto optimal. -/
theorem constrainedFPO_of_tight_dual_rowSigns {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (hA : IsBalanced A) (hα : ∀ i, 0 < α i)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g)
    (hshort : ∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0)
    (hlong : ∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) :
    IsConstrainedFPO v A := by
  have hedge :
      (∑ i : Fin n, ∑ g ∈ bundle A i, edgeSlack v α ξ p i g) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro g hg
    unfold edgeSlack
    exact sub_eq_zero.mpr (htight i g hg)
  have hrow : (∑ i : Fin n, rowSlack A ξ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases rowExtra_zero_or_one A hA i with hz | ho
    · simp [rowSlack, hz, max_eq_right (hshort i hz)]
    · simp [rowSlack, ho, max_eq_left (hlong i ho)]
  have heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A) := by
    have hgap := balanced_dual_gap_eq v α ξ p A
    rw [hedge, hrow] at hgap
    linarith
  exact constrainedFPO_of_exact_positive_dual v A α ξ p hα hd heq

/-- Item prices can be eliminated: the owner's adjusted score bounds every
agent's adjusted score. This is a system of linear inequalities in just the
weight and row-potential coordinates. -/
theorem constrainedFPO_of_owner_adjusted_score_max {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (A : Allocation n m)
    (α ξ : Fin n → ℝ)
    (hA : IsBalanced A) (hα : ∀ i, 0 < α i)
    (hmax : ∀ i g,
      α i * v i g - ξ i ≤ α (A g) * v (A g) g - ξ (A g))
    (hshort : ∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0)
    (hlong : ∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) :
    IsConstrainedFPO v A := by
  let p : Fin m → ℝ := fun g => α (A g) * v (A g) g - ξ (A g)
  have hd : DualFeasible v α ξ p := by
    intro i g
    dsimp [p]
    linarith [hmax i g]
  have htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g := by
    intro i g hg
    have hgi : A g = i := by simpa [bundle] using hg
    dsimp [p]
    rw [hgi]
    ring
  exact constrainedFPO_of_tight_dual_rowSigns v A α ξ p
    hA hα hd htight hshort hlong

end FairDivision.Optimization
