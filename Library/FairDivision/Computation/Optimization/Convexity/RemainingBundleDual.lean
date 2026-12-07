import FairDivision.Computation.Optimization.Flow.ResidualRemovalBounds
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# The dual inequality after allowed item removals

Applying dual feasibility to the remaining target bundle and assigned-edge
tightness to the remaining own bundle bounds the weighted fairness residual
by the remaining price gap and row-potential charge.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The actual bundle after an allowed optional item removal. -/
def bundleAfterRemoval {n m : ℕ}
    (A : BalancedAllocation n m) (i : Fin n)
    (o : Option (Fin m)) : Finset (Fin m) :=
  o.elim (bundle A.1 i) (fun g => (bundle A.1 i).erase g)

theorem bundleAfterRemoval_subset {n m : ℕ}
    (A : BalancedAllocation n m) (i : Fin n)
    (o : Option (Fin m)) :
    bundleAfterRemoval A i o ⊆ bundle A.1 i := by
  cases o <;> simp [bundleAfterRemoval, Finset.erase_subset]

theorem sum_bundleAfterRemoval {n m : ℕ}
    (A : BalancedAllocation n m) (i : Fin n)
    (o : Option (Fin m)) (ho : IsAllowedRemoval A i o)
    (u : Fin m → ℝ) :
    (∑ g ∈ bundleAfterRemoval A i o, u g) =
      (∑ g ∈ bundle A.1 i, u g) - removalValue u o := by
  cases o with
  | none => simp [bundleAfterRemoval, removalValue]
  | some g =>
      have hg : g ∈ bundle A.1 i := ho
      have hsum := Finset.add_sum_erase (bundle A.1 i) u hg
      simp only [bundleAfterRemoval, removalValue, Option.elim_some]
      linarith

/-- The exact primal-dual comparison after the chosen removals. -/
theorem weightedResidual_le_remainingPriceGap {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (i j : Fin n) (c g : Option (Fin m))
    (hc : IsAllowedRemoval A i c)
    (hg : IsAllowedRemoval A j g)
    (hα : 0 ≤ α i)
    (hd : DualFeasible v α ξ p)
    (htight : ∀ x ∈ bundle A.1 i,
      edgeSlack v α ξ p i x = 0) :
    α i * fairnessResidual hn hmn v A i j ≤
      ((∑ x ∈ bundleAfterRemoval A j g, p x) -
        (∑ x ∈ bundleAfterRemoval A i c, p x)) +
      (((bundleAfterRemoval A j g).card : ℝ) -
        ((bundleAfterRemoval A i c).card : ℝ)) * ξ i := by
  let T := bundleAfterRemoval A j g
  let O := bundleAfterRemoval A i c
  have hres := fairnessResidual_le_removal_gap hn hmn v A i j c g hc hg
  have hresα := mul_le_mul_of_nonneg_left hres hα
  have hTsum := sum_bundleAfterRemoval A j g hg (v i)
  have hOsum := sum_bundleAfterRemoval A i c hc (v i)
  simp only [additiveValue] at hresα
  have hTfeas : α i * (∑ x ∈ T, v i x) ≤
      (T.card : ℝ) * ξ i + ∑ x ∈ T, p x := by
    calc
      α i * (∑ x ∈ T, v i x) = ∑ x ∈ T, α i * v i x := by
        rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ T, (ξ i + p x) := by
        apply Finset.sum_le_sum
        intro x _
        exact hd i x
      _ = (T.card : ℝ) * ξ i + ∑ x ∈ T, p x := by
        simp [Finset.sum_add_distrib, mul_comm]
  have hOexact : α i * (∑ x ∈ O, v i x) =
      (O.card : ℝ) * ξ i + ∑ x ∈ O, p x := by
    calc
      α i * (∑ x ∈ O, v i x) = ∑ x ∈ O, α i * v i x := by
        rw [Finset.mul_sum]
      _ = ∑ x ∈ O, (ξ i + p x) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxown : x ∈ bundle A.1 i :=
          bundleAfterRemoval_subset A i c hx
        have hs := htight x hxown
        unfold edgeSlack at hs
        linarith
      _ = (O.card : ℝ) * ξ i + ∑ x ∈ O, p x := by
        simp [Finset.sum_add_distrib, mul_comm]
  dsimp [T, O] at hTfeas hOexact ⊢
  nlinarith [hresα, hTsum, hOsum, hTfeas, hOexact]

end FairDivision.Optimization
