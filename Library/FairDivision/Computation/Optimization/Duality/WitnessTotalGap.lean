import FairDivision.Computation.Optimization.Convexity.ExactWitnessFrame
import FairDivision.Computation.Optimization.Prices.RegularizedDual
import FairDivision.Computation.Optimization.Duality.DualSlack
import FairDivision.Computation.Optimization.Convexity.ScoreMax

/-!
# A continuous total primal-dual gap for the FE witness family

On a fixed compact witness frame, every allocation has a nonnegative
duality gap. The sum of these gaps is continuous, and its zero forces
exact primal-dual equality for every witness at once.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

noncomputable def witnessTotalGap {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (rho : ℝ)
    (B : Fin n → BalancedAllocation n m)
    (q : stdSimplex ℝ (Fin n) × DualPoint n m) : ℝ :=
  ∑ a : Fin n,
    (balancedDualObjective q.2.1 q.2.2 -
      weightedWelfare v (simplexWeights rho q.1)
        (integralFractional (B a).1))

theorem witnessTotalGap_continuous {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (rho : ℝ)
    (B : Fin n → BalancedAllocation n m) :
    Continuous (witnessTotalGap v rho B) := by
  let X := stdSimplex ℝ (Fin n) × DualPoint n m
  have hα (i : Fin n) :
      Continuous (fun q : X => simplexWeights rho q.1 i) :=
    (simplexWeights_continuous rho i).comp continuous_fst
  have hp (g : Fin m) :
      Continuous (fun q : X => q.2.2 g) :=
    (continuous_apply g).comp (continuous_snd.comp continuous_snd)
  unfold witnessTotalGap
  apply continuous_finsetSum
  intro a _
  have hWelfare : Continuous (fun q : X =>
      weightedWelfare v (simplexWeights rho q.1)
        (integralFractional (B a).1)) := by
    have hScore := balancedScore_continuous v
      (fun q : X => simplexWeights rho q.1)
      (fun q : X => q.2.2) hα hp 0 (B a).1
    simpa [balancedScore] using hScore
  exact (balancedDualObjective_continuous.comp continuous_snd).sub hWelfare

theorem witnessTotalGap_nonneg {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma M : ℝ)
    (B : Fin n → BalancedAllocation n m)
    (q : stdSimplex ℝ (Fin n) × DualPoint n m)
    (hq : q ∈ exactWitnessFrame hn hmn v rho gamma M B) :
    0 ≤ witnessTotalGap v rho B q := by
  obtain ⟨_, _, hd⟩ := hq.1
  unfold witnessTotalGap
  apply Finset.sum_nonneg
  intro a _
  exact sub_nonneg.mpr (integral_welfare_le_balancedDual
    v (simplexWeights rho q.1) q.2.1 q.2.2
      (B a).1 (B a).2 hd)

theorem witnessTotalGap_zero_iff {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma M : ℝ)
    (B : Fin n → BalancedAllocation n m)
    (q : stdSimplex ℝ (Fin n) × DualPoint n m)
    (hq : q ∈ exactWitnessFrame hn hmn v rho gamma M B) :
    witnessTotalGap v rho B q = 0 ↔
      ∀ a : Fin n, balancedDualObjective q.2.1 q.2.2 =
        weightedWelfare v (simplexWeights rho q.1)
          (integralFractional (B a).1) := by
  obtain ⟨_, _, hd⟩ := hq.1
  constructor
  · intro hzero a
    have hTermNonneg (b : Fin n) :
        0 ≤ balancedDualObjective q.2.1 q.2.2 -
          weightedWelfare v (simplexWeights rho q.1)
            (integralFractional (B b).1) :=
      sub_nonneg.mpr (integral_welfare_le_balancedDual
        v (simplexWeights rho q.1) q.2.1 q.2.2
          (B b).1 (B b).2 hd)
    have hle : balancedDualObjective q.2.1 q.2.2 -
        weightedWelfare v (simplexWeights rho q.1)
          (integralFractional (B a).1) ≤
          witnessTotalGap v rho B q := by
      unfold witnessTotalGap
      exact Finset.single_le_sum (fun b _ => hTermNonneg b)
        (Finset.mem_univ a)
    linarith [hTermNonneg a]
  · intro hEq
    unfold witnessTotalGap
    apply Finset.sum_eq_zero
    intro a _
    rw [← hEq a]
    ring

end FairDivision.Optimization
