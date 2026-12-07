import FairDivision.Computation.Optimization.Duality.DualSlack
import FairDivision.Computation.Optimization.Prices.FairnessResidual

/-!
# Row signs from a finite duality gap

In the exact Section 3 proof, complementary slackness forces a short
bundle at negative row potential. The Section 4 argument keeps the
quantitative version: if the total nonnegative duality gap is at most
`δ`, a row potential below `-δ` cannot accompany a long bundle.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Each individual nonnegative row slack is bounded by the total duality
gap of a balanced integral allocation. -/
theorem rowSlack_le_dual_gap {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p) (i : Fin n) :
    rowSlack A.1 ξ i ≤
      balancedDualObjective ξ p -
        weightedWelfare v α (integralFractional A.1) := by
  let E : ℝ := ∑ k : Fin n, ∑ g ∈ bundle A.1 k,
    edgeSlack v α ξ p k g
  let R : ℝ := ∑ k : Fin n, rowSlack A.1 ξ k
  have hE : 0 ≤ E := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro g _
    exact edgeSlack_nonneg v α ξ p hd k g
  have hR : rowSlack A.1 ξ i ≤ R := by
    dsimp [R]
    exact Finset.single_le_sum
      (fun k _ => rowSlack_nonneg A.1 A.2 ξ k)
      (Finset.mem_univ i)
  have hgap := balanced_dual_gap_eq v α ξ p A.1
  rw [hgap]
  change rowSlack A.1 ξ i ≤ E + R
  linarith

/-- Under a finite gap of at most `δ`, `ξᵢ<-δ` forces the bundle to have
the short balanced cardinality. -/
theorem short_bundle_of_row_potential_lt_neg_slack {n m : ℕ}
    (hmod : m % n ≠ 0)
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (A : BalancedAllocation n m)
    (hd : DualFeasible v α ξ p)
    (δ : ℝ)
    (hgap : balancedDualObjective ξ p -
      weightedWelfare v α (integralFractional A.1) ≤ δ)
    (i : Fin n) (hξ : ξ i < -δ) :
    (bundle A.1 i).card = m / n := by
  have hrow : rowSlack A.1 ξ i ≤ δ :=
    (rowSlack_le_dual_gap v α ξ p A hd i).trans hgap
  rcases A.2 i with hshort | hlong
  · exact hshort
  · have hcard : (bundle A.1 i).card = m / n + 1 := by
      simpa [upperSize, hmod] using hlong
    have hextra : rowExtra A.1 i = 1 := by
      simp [rowExtra, hcard]
    have hmax : 0 ≤ max (ξ i) 0 := le_max_right _ _
    unfold rowSlack at hrow
    rw [hextra] at hrow
    nlinarith

end FairDivision.FE
