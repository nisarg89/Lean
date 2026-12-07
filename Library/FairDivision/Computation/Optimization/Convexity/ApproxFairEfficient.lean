import FairDivision.Computation.Optimization.Convexity.KKMExactCommonFrame
import FairDivision.Computation.Optimization.Convexity.ExactWitnessConsolidationNonzero
import FairDivision.Computation.Optimization.Convexity.ExactWitnessConsolidationExact
import FairDivision.Computation.Optimization.Duality.ExactDualFPO

/-!
# Positive-weight efficient allocation at every fairness tolerance

The exact KKM witness frame supplies a common feasible dual, signed
interlacing, and minimum-divergence witnesses. The two balance-case
consolidation theorems select one residual-≤γ allocation. Its positive
exact dual certificate also gives constrained fractional Pareto optimality.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_approx_fair_constrainedFPO {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ A : BalancedAllocation n m,
      IsConstrainedFPO v A.1 ∧
        ∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ gamma := by
  obtain ⟨rho, hrho, hrhoUpper, B, q, hframe, hEq⟩ :=
    exists_exact_kkm_witness_frame hn hmn v gamma hgamma
  have hd : DualFeasible v (simplexWeights rho q.1) q.2.1 q.2.2 :=
    hframe.1.2.2
  have hMin : ∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) q.1 a ≤
        fairnessDivergence hn hmn v rho gamma (B a) q.1 k :=
    hframe.2.1
  have hαpos (i : Fin n) : 0 < simplexWeights rho q.1 i :=
    (simplexWeights_bounds hn rho hrho hrhoUpper q.1 i).1
  have hPos (a b i : Fin n) (k : ℕ) (hk : k < m / n + 1) :
      finitePrefixBest q.2.2 (bundle (B a).1 i) (k + 2) -
          finitePrefixBest q.2.2 (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest q.2.2 (bundle (B b).1 i) (k + 1) -
          finitePrefixBest q.2.2 (bundle (B b).1 i) k := by
    have h := (hframe.2.2 a b i k hk).1
    simpa only [finitePrefixBest_fin] using h
  have hNeg (a b i : Fin n) (k : ℕ) (hk : k < m / n + 1) :
      finitePrefixBest (fun g => -q.2.2 g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -q.2.2 g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -q.2.2 g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -q.2.2 g) (bundle (B a).1 i) k := by
    have h := (hframe.2.2 a b i k hk).2
    simpa only [finitePrefixBest_fin] using h
  have hFair : ∃ a : Fin n, ∀ i j : Fin n,
      fairnessResidual hn hmn v (B a) i j ≤ gamma := by
    by_cases hmod : m % n = 0
    · exact exists_fair_exact_witness_exact hn hmn hmod v
        rho gamma hrho hgamma hrhoUpper q.1 q.2.1 q.2.2 B
        hd hEq
        (fun a b i k hk => hPos a b i k (by omega))
        (fun a b i k hk => hNeg a b i k (by omega)) hMin
    · exact exists_fair_exact_witness_nonzero hn hmn hmod v
        rho gamma hrho hgamma hrhoUpper q.1 q.2.1 q.2.2 B
        hd hEq
        (fun a b i k hk => hPos a b i k (by omega))
        (fun a b i k hk => hNeg a b i k (by omega)) hMin
  obtain ⟨a, hres⟩ := hFair
  refine ⟨B a, ?_, hres⟩
  exact constrainedFPO_of_exact_positive_dual
    v (B a).1 (simplexWeights rho q.1) q.2.1 q.2.2
      hαpos hd (hEq a)

end FairDivision.Optimization
