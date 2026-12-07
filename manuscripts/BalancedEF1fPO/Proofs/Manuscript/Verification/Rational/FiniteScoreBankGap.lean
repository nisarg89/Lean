import FairDivision.Computation.Optimization.Duality.BoundedDual
import FairDivision.Computation.Optimization.Prices.RegularizedDualGap
import FairDivision.Computation.Optimization.Convexity.ScoreWelfareGap
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformParetoImprovement
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PerturbationEfficiency

/-!
# Finite score-bank gaps in the manuscript's singleton-value box

The existing bounded-dual optimum is installed in the actual `4V+1` box.
The regularization and prefix penalties give the displayed total gap.
The integer Pareto-gap lemma then turns the smaller prefix-only loss into
exact constrained fPO for each already retained score maximizer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Same regularization argument as the shared dual-gap theorem, with the
manuscript's maximum-singleton-value box in place of the L1 envelope. -/
theorem scoreMax_dual_gap_at_value_bound {n m : ℕ} (hn : 0<n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ) (V lam eps : ℝ)
    (hV : 0≤V) (hValues : ∀ i g,|v i g|≤V)
    (hα : ∀ i,0≤α i ∧ α i≤1) (hlam : 0≤lam) (heps : 0≤eps)
    (z : DualPoint n m) (hz : z∈dualFeasibleBox v α (4*V+1))
    (hreg : ∀ y∈dualFeasibleBox v α (4*V+1),
      regularizedDualObjective lam z≤regularizedDualObjective lam y)
    (A : Allocation n m) (hA : IsScoreMax v α z.2 eps A) :
    balancedDualObjective z.1 z.2-weightedWelfare v α (integralFractional A)≤
      lam*((n+m : ℕ)*(4*V+1)^2)+eps*pricePrefixBound n m (4*V+1) := by
  have hWeighted : ∀ i g,|α i*v i g|≤V := by
    intro i g
    rw [abs_mul,abs_of_nonneg (hα i).1]
    exact (mul_le_mul_of_nonneg_right (hα i).2 (abs_nonneg _)).trans (by simpa using hValues i g)
  obtain ⟨B,hB,xi,p,hd,hEq,hXi,hP⟩ := exists_bounded_integral_dual_optimum hn hmn v α V hWeighted
  let optimum : DualPoint n m := (xi,p)
  have hBox : optimum∈dualFeasibleBox v α (4*V+1) := by
    refine ⟨?_,?_,hd⟩
    · intro i; have:=hXi i; dsimp [optimum]; linarith
    · intro g; have:=hP g; dsimp [optimum]; linarith
  have hPenalty := dualQuadraticPenalty_le_box optimum (4*V+1) (by linarith) hBox.1 hBox.2.1
  have hRegularized := regularized_objective_gap
    (fun q : DualPoint n m=>balancedDualObjective q.1 q.2) dualQuadraticPenalty lam
    ((n+m : ℕ)*(4*V+1)^2) hlam dualQuadraticPenalty_nonneg z optimum
    (hreg optimum hBox) hPenalty
  obtain ⟨C,hC,hMaximum,_,hScoreGap⟩ := scoreMax_welfare_gap hn v α z.2 eps (4*V+1)
    heps (by linarith) hz.2.1 A hA
  have hCompare := hMaximum (integralFractional B) (balanced_integral_fractional B hB)
  change balancedDualObjective z.1 z.2 - balancedDualObjective xi p ≤ _ at hRegularized
  rw [hEq] at hRegularized
  linarith

/-- A literal weighted-welfare loss below the integer Pareto gap suffices
for exact constrained fPO. This never replaces the retained allocation. -/
theorem fpo_of_integer_welfare_loss {n m : ℕ} (hn : 0<n)
    (v : Fin n → Fin m → ℤ) (V : ℕ) (hV : ∀ i g,|v i g|≤(V : ℤ))
    (α : Fin n → ℝ) (A : Allocation n m) (hA : IsBalanced A)
    (rho loss : ℝ) (hRho : 0<rho) (hFloor : ∀ i,rho≤α i)
    (hSmall : loss < rho *
      (((1/(((n+1).factorial : ℚ)*
        ((n+1)*(2*(m*V)+1)^2+1 : ℕ)^(n+1))) : ℚ) : ℝ))
    (hLoss : ∀ x,IsBalancedFractional x →
      weightedWelfare (fun i g=>(v i g : ℝ)) α x-
        weightedWelfare (fun i g=>(v i g : ℝ)) α (integralFractional A)≤loss) :
    IsConstrainedFPO (fun i g=>(v i g : ℝ)) A := by
  classical
  by_contra hNot
  unfold IsConstrainedFPO at hNot
  push_neg at hNot
  obtain ⟨x,hx,hDom,hStrict⟩ := hNot
  obtain ⟨z,hz,hBetter,hGain⟩ := exists_uniform_balanced_pareto_improvement hn v V hV A hA x hx
    (by intro i; rw [integerUtility_cast_real]; exact hDom i)
    (by obtain ⟨i,hi⟩:=hStrict; exact ⟨i,by rw [integerUtility_cast_real]; exact hi⟩)
  have hWeighted := weighted_gain_of_pareto_gain (fun i g=>(v i g : ℝ)) α A z rho _ hRho.le hFloor
    (by intro i; simpa only [integerUtility_cast_real] using hBetter i)
    (by simpa only [integerUtility_cast_real] using hGain)
  exact (not_lt_of_ge (hWeighted.trans (hLoss z hz))) hSmall

end FairDivision.FE
