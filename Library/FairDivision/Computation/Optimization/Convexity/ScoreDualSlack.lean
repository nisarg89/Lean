import FairDivision.Computation.Optimization.Convexity.ScoreWelfareGap
import FairDivision.Computation.Optimization.Prices.RegularizedDualGap
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# Total dual slack of a perturbed-score maximizer

The regularized dual gap and the prefix-score welfare gap add. The exact
dual-gap identity then bounds the sum of all nonnegative assigned-edge and
row slacks by the two perturbation errors.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The manuscript's total-slack estimate for a score maximizer and a
regularized boxed dual minimizer. -/
theorem scoreMax_total_slack_bound {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1)
    (lam eps : ℝ) (hlam : 0 ≤ lam) (heps : 0 ≤ eps)
    (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox v α (dualBoxRadius v))
    (hreg : ∀ w ∈ dualFeasibleBox v α (dualBoxRadius v),
      regularizedDualObjective lam z ≤ regularizedDualObjective lam w)
    (A : Allocation n m) (hA : IsScoreMax v α z.2 eps A) :
    (∑ i : Fin n, ∑ g ∈ bundle A i,
      edgeSlack v α z.1 z.2 i g) +
      (∑ i : Fin n, rowSlack A z.1 i) ≤
        lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) +
          eps * pricePrefixBound n m (dualBoxRadius v) := by
  obtain ⟨Adual, hAdual, hdual⟩ :=
    regularizedDual_integral_gap hn hmn v α hα lam hlam z hreg
  have hM : 0 ≤ dualBoxRadius v := by
    unfold dualBoxRadius
    linarith [valueL1Bound_nonneg v]
  obtain ⟨Aopt, hAopt, hmax, _, hscoregap⟩ :=
    scoreMax_welfare_gap hn v α z.2 eps (dualBoxRadius v)
      heps hM hz.2.1 A hA
  have hcompare : weightedWelfare v α (integralFractional Adual) ≤
      weightedWelfare v α (integralFractional Aopt) :=
    hmax (integralFractional Adual)
      (balanced_integral_fractional Adual hAdual)
  have hgap : balancedDualObjective z.1 z.2 -
      weightedWelfare v α (integralFractional A) ≤
        lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) +
          eps * pricePrefixBound n m (dualBoxRadius v) := by
    linarith
  rw [balanced_dual_gap_eq v α z.1 z.2 A] at hgap
  exact hgap

end FairDivision.Optimization
