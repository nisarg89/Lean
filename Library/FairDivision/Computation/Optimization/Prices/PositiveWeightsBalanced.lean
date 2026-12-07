import FairDivision.Computation.Optimization.Prices.PositiveWeightsPolytope
import FairDivision.Computation.Optimization.Flow.IntegralOptimum
import FairDivision.Computation.Optimization.Duality.BalancedStrongDuality
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# Positive weights and a compact dual test at balanced Pareto allocations

Fractional Pareto optimality of a balanced integral allocation supplies
strictly positive weights. The finite-polytope separation argument is applied
to utility vectors of all balanced integral allocations; convexity puts their
hull inside the feasible fractional utility set. Rectangular integrality then
extends the supporting inequality to every feasible fractional allocation.

The final owner-score statement removes item prices from the optimal dual.
It has only two agent-indexed families of unknowns, independent of the number
of items. This is a mathematical completeness theorem, not a bit-cost bound.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Every balanced constrained-fPO integral allocation maximizes a strictly
positive weighted welfare objective over the whole balanced fractional
polytope. -/
theorem exists_positive_weights_of_balanced_fPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hfpo : IsConstrainedFPO v A) :
    ∃ α : Fin n → ℝ,
      (∀ i, 0 < α i) ∧
      ∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
        weightedWelfare v α x ≤
          weightedWelfare v α (integralFractional A) := by
  classical
  let J := {B : Allocation n m // IsBalanced B}
  letI : Fintype J := Fintype.ofFinite J
  let p : J → Fin n → ℝ :=
    fun B i => additiveValue v i (bundle B.1 i)
  let f : (Fin n → Fin m → ℝ) → (Fin n → ℝ) :=
    fun x i => fractionalValue v x i
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro x y
      funext i
      simp [f, fractionalValue, Pi.add_apply, add_mul,
        Finset.sum_add_distrib]
    · intro c x
      funext i
      simp [f, fractionalValue, Pi.smul_apply, smul_eq_mul,
        mul_assoc, Finset.mul_sum]
  let S : Set (Fin n → ℝ) := f '' balancedFractionalSet n m
  have hSconvex : Convex ℝ S :=
    (balancedFractionalSet_convex n m).is_linear_image hf
  have hrange : Set.range p ⊆ S := by
    rintro z ⟨B, rfl⟩
    refine ⟨integralFractional B.1,
      balanced_integral_fractional B.1 B.2, ?_⟩
    funext i
    simp [f, p]
  have hhull : convexHull ℝ (Set.range p) ⊆ S :=
    convexHull_min hrange hSconvex
  let a : J := ⟨A, hA⟩
  have ha : p a ∈ convexHull ℝ (Set.range p) :=
    subset_convexHull ℝ (Set.range p) (Set.mem_range_self a)
  have hpareto : ParetoMaximalAt (convexHull ℝ (Set.range p)) (p a) := by
    refine ⟨ha, ?_⟩
    intro z hz hdom
    obtain ⟨x, hx, rfl⟩ := hhull hz
    by_contra hbad
    have hsome : ∃ i : Fin n, p a i < f x i := by
      by_contra hnone
      push_neg at hnone
      have hle :
          (∑ i : Fin n, (f x i - p a i)) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => sub_nonpos.mpr (hnone i))
      exact hbad hle
    have hweak : ∀ i : Fin n,
        additiveValue v i (bundle A i) ≤ fractionalValue v x i := by
      intro i
      simpa [p, a, f] using hdom i
    have hstrict : ∃ i : Fin n,
        additiveValue v i (bundle A i) < fractionalValue v x i := by
      simpa [p, a, f] using hsome
    exact hfpo x hx ⟨hweak, hstrict⟩
  obtain ⟨α, hα, hsupport⟩ :=
    exists_strictly_positive_supporting_weights p (p a) hpareto
  refine ⟨α, hα, ?_⟩
  intro x hx
  obtain ⟨B, hB, hge⟩ :=
    exists_balanced_integral_welfare_ge hn v α x hx
  have hBmem : p (⟨B, hB⟩ : J) ∈ convexHull ℝ (Set.range p) :=
    subset_convexHull ℝ (Set.range p)
      (Set.mem_range_self (⟨B, hB⟩ : J))
  have hBA := hsupport _ hBmem
  have hBA' :
      weightedWelfare v α (integralFractional B) ≤
        weightedWelfare v α (integralFractional A) := by
    simpa [weightedWelfare, p, a, fractionalValue_integral] using hBA
  exact hge.trans hBA'

/-- A balanced constrained-fPO allocation has a positive-weight optimal dual
whose item prices can be eliminated in favor of owner-adjusted scores. -/
theorem exists_owner_adjusted_score_dual_of_balanced_fPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (A : Allocation n m) (hA : IsBalanced A)
    (hfpo : IsConstrainedFPO v A) :
    ∃ α ξ : Fin n → ℝ,
      (∀ i, 0 < α i) ∧
      (∀ i g,
        α i * v i g - ξ i ≤
          α (A g) * v (A g) g - ξ (A g)) ∧
      (∀ i : Fin n, rowExtra A i = 0 → ξ i ≤ 0) ∧
      (∀ i : Fin n, rowExtra A i = 1 → 0 ≤ ξ i) := by
  obtain ⟨α, hα, hmaxA⟩ :=
    exists_positive_weights_of_balanced_fPO hn v A hA hfpo
  obtain ⟨xopt, hxopt, _, ξ, p, hd, hdual⟩ :=
    exists_balanced_dual_optimum hn v α
  have hweak := weightedWelfare_le_balancedDual v α ξ p
    (integralFractional A) (balanced_integral_fractional A hA) hd
  have heq : balancedDualObjective ξ p =
      weightedWelfare v α (integralFractional A) := by
    linarith [hmaxA xopt hxopt, hdual]
  have htight := (complementary_slackness v α ξ p A hA hd heq).1
  have hsign := complementary_row_signs v α ξ p A hA hd heq
  refine ⟨α, ξ, hα, ?_, hsign.1, hsign.2⟩
  intro i g
  have hg : g ∈ bundle A (A g) := by simp [bundle]
  have howner := htight (A g) g hg
  unfold edgeSlack at howner
  have hi := hd i g
  linarith

end FairDivision.Optimization
