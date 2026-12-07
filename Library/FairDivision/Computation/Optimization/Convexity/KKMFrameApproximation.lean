import FairDivision.Computation.Optimization.Convexity.KKMCommonWitnesses
import FairDivision.Computation.Optimization.Convexity.ExactWitnessFrame
import FairDivision.Computation.Optimization.Duality.WitnessTotalGap
import FairDivision.Computation.Optimization.Convexity.ScoreDualSlack

/-!
# Regularized KKM witnesses inside a compact frame

Every sufficiently small positive perturbation yields one common simplex
point, a bounded feasible dual, and one score-maximizing witness per agent.
The resulting fixed allocation tuple satisfies the frame's closed
conditions, while its total primal-dual gap has an explicit error bound.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The existing compact-frame/gap argument, factored once from its
particular boundary estimate. The common witnesses and selected dual are
unchanged; callers may sharpen only the preceding boundary bound. -/
theorem exists_kkm_frame_approximation_of_common {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma eps lam : ℝ)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (heps : 0 < eps) (hlam : 0 < lam)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hCommon : ∃ w : stdSimplex ℝ (Fin n), ∃ z : DualPoint n m,
      z ∈ dualFeasibleBox v (simplexWeights rho w) (dualBoxRadius v) ∧
      (∀ q ∈ dualFeasibleBox v (simplexWeights rho w) (dualBoxRadius v),
        regularizedDualObjective lam z ≤ regularizedDualObjective lam q) ∧
      ∀ i : Fin n, ∃ A : BalancedAllocation n m,
        IsScoreMax v (simplexWeights rho w) z.2 eps A.1 ∧
        ∀ k : Fin n, fairnessDivergence hn hmn v rho gamma A w i ≤
          fairnessDivergence hn hmn v rho gamma A w k) :
    ∃ B : Fin n → BalancedAllocation n m,
      ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
        q ∈ exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B ∧
        witnessTotalGap v rho B q ≤
          (n : ℝ) * (lam * ((n + m : ℕ) * (dualBoxRadius v)^2) +
            eps * pricePrefixBound n m (dualBoxRadius v)) := by
  obtain ⟨w,z,hzmem,hzreg,hw⟩ := hCommon
  let B : Fin n → BalancedAllocation n m := fun a => (hw a).choose
  have hB (a : Fin n) :
      IsScoreMax v (simplexWeights rho w) z.2 eps (B a).1 ∧
        ∀ k : Fin n,
          fairnessDivergence hn hmn v rho gamma (B a) w a ≤
            fairnessDivergence hn hmn v rho gamma (B a) w k :=
    (hw a).choose_spec
  have hFrame : (w, z) ∈
      exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B := by
    refine ⟨hzmem, ?_, ?_⟩
    · intro a k
      exact (hB a).2 k
    · intro a b
      exact scoreMax_signedPriceInterlaces v (simplexWeights rho w)
        z.2 eps heps (B a).1 (B b).1 (hB a).1 (hB b).1
  have hα (i : Fin n) :
      0 ≤ simplexWeights rho w i ∧ simplexWeights rho w i ≤ 1 := by
    have h := simplexWeights_bounds hn rho hrho hrhoUpper w i
    exact ⟨le_of_lt h.1, h.2⟩
  have hEach (a : Fin n) :
      balancedDualObjective z.1 z.2 -
        weightedWelfare v (simplexWeights rho w)
          (integralFractional (B a).1) ≤
        lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) +
          eps * pricePrefixBound n m (dualBoxRadius v) := by
    have h := scoreMax_total_slack_bound hn hmn v
      (simplexWeights rho w) hα lam eps
      (le_of_lt hlam) (le_of_lt heps) z hzmem hzreg
      (B a).1 (hB a).1
    rw [← balanced_dual_gap_eq v (simplexWeights rho w)
      z.1 z.2 (B a).1] at h
    exact h
  refine ⟨B, (w, z), hFrame, ?_⟩
  unfold witnessTotalGap
  calc
    (∑ a : Fin n,
      (balancedDualObjective z.1 z.2 -
        weightedWelfare v (simplexWeights rho w)
          (integralFractional (B a).1))) ≤
      ∑ _a : Fin n,
        (lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) +
          eps * pricePrefixBound n m (dualBoxRadius v)) := by
        apply Finset.sum_le_sum
        intro a _
        exact hEach a
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring


theorem exists_kkm_frame_approximation {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma eps lam : ℝ)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (heps : 0 < eps) (hlam : 0 < lam)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hmargin :
      (n : ℝ) *
        (eps * pricePrefixBound n m (dualBoxRadius v) +
          2 * rho * valueL1Bound v) <
      gamma * (1 / (n : ℝ) - rho) -
        4 * rho * valueL1Bound v) :
    ∃ B : Fin n → BalancedAllocation n m,
      ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
        q ∈ exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B ∧
        witnessTotalGap v rho B q ≤
          (n : ℝ) *
            (lam * ((n + m : ℕ) * (dualBoxRadius v) ^ 2) +
              eps * pricePrefixBound n m (dualBoxRadius v)) := by
  obtain ⟨z,hzcont,w,hzmem,hzreg,hw⟩ :=
    exists_kkm_common_witnesses hn hmn v rho gamma eps lam
      hrho hgamma heps.le hlam hrhoUpper hmargin
  exact exists_kkm_frame_approximation_of_common hn hmn v rho gamma eps lam
    hrho hgamma heps hlam hrhoUpper ⟨w,z w,hzmem,hzreg,hw⟩

end FairDivision.Optimization
