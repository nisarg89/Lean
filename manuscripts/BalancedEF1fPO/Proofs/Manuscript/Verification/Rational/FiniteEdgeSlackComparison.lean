import FairDivision.Computation.Optimization.Convexity.RemainingBundleDual
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# Weighted FE comparison with finite assigned-edge slack

The Section 3 dual comparison used exact assigned-edge tightness.
Section 4 has total duality gap at most `δ`. Every assigned-edge slack is
nonnegative, so the own remaining bundle contributes at most `δ` extra
to the same comparison.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The assigned-edge slack on one agent's bundle is bounded by the
whole integral primal-dual gap. -/
theorem own_edgeSlack_le_dual_gap {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p) (i : Fin n) :
    (∑ g ∈ bundle A.1 i, edgeSlack v α ξ p i g) ≤
      balancedDualObjective ξ p -
        weightedWelfare v α (integralFractional A.1) := by
  let E : ℝ := ∑ k : Fin n, ∑ g ∈ bundle A.1 k,
    edgeSlack v α ξ p k g
  let R : ℝ := ∑ k : Fin n, rowSlack A.1 ξ k
  have hE : (∑ g ∈ bundle A.1 i, edgeSlack v α ξ p i g) ≤ E := by
    dsimp [E]
    exact Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg
        (fun g _ => edgeSlack_nonneg v α ξ p hd k g))
      (Finset.mem_univ i)
  have hR : 0 ≤ R := by
    dsimp [R]
    exact Finset.sum_nonneg (fun k _ => rowSlack_nonneg A.1 A.2 ξ k)
  have hgap := balanced_dual_gap_eq v α ξ p A.1
  rw [hgap]
  change (∑ g ∈ bundle A.1 i, edgeSlack v α ξ p i g) ≤ E + R
  linarith

/-- The original remaining-bundle comparison acquires only the total
assigned-edge slack on the own bundle. -/
theorem weightedResidual_le_remainingPriceGap_with_slack {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (i j : Fin n) (c g : Option (Fin m))
    (hc : IsAllowedRemoval A i c)
    (hg : IsAllowedRemoval A j g)
    (hα : 0 ≤ α i)
    (hd : DualFeasible v α ξ p)
    (δ : ℝ)
    (hgap : balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional A.1) ≤ δ) :
    α i * fairnessResidual hn hmn v A i j ≤
      ((∑ x ∈ bundleAfterRemoval A j g, p x) -
        (∑ x ∈ bundleAfterRemoval A i c, p x)) +
      (((bundleAfterRemoval A j g).card : ℝ) -
        ((bundleAfterRemoval A i c).card : ℝ)) * ξ i + δ := by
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
  have hOslack : (O.card : ℝ) * ξ i + ∑ x ∈ O, p x -
      α i * (∑ x ∈ O, v i x) ≤ δ := by
    have hsubset := bundleAfterRemoval_subset A i c
    have hsumle : (∑ x ∈ O, edgeSlack v α ξ p i x) ≤
        ∑ x ∈ bundle A.1 i, edgeSlack v α ξ p i x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun x _ _ => edgeSlack_nonneg v α ξ p hd i x)
    have hown := own_edgeSlack_le_dual_gap v α ξ p A hd i
    have hO : (∑ x ∈ O, edgeSlack v α ξ p i x) =
        (O.card : ℝ) * ξ i + ∑ x ∈ O, p x -
          α i * (∑ x ∈ O, v i x) := by
      simp [edgeSlack, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
    rw [← hO]
    exact hsumle.trans (hown.trans hgap)
  dsimp [T, O] at hTfeas hOslack ⊢
  nlinarith [hresα, hTsum, hOsum, hTfeas, hOslack]

end FairDivision.FE
