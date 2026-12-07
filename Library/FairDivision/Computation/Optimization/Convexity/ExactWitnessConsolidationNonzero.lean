import FairDivision.Computation.Optimization.Prices.CommonWitnessIntervals
import FairDivision.Computation.Optimization.Prices.FairnessPriceComparison
import FairDivision.Computation.Optimization.Prices.FairnessConsolidation

/-!
# Consolidating exact FE witnesses when a short bundle is possible

At a common KKM point, exact primal-dual optimality and signed price
interlacing provide common price intervals. Their endpoint comparison
supplies the premise of the ordered-flow consolidation theorem.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_fair_exact_witness_nonzero {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hweight : (n : ℝ) * rho < 1)
    (w : stdSimplex ℝ (Fin n))
    (ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (B : Fin n → BalancedAllocation n m)
    (hd : DualFeasible v (simplexWeights rho w) ξ p)
    (hEq : ∀ a : Fin n, balancedDualObjective ξ p =
      weightedWelfare v (simplexWeights rho w)
        (integralFractional (B a).1))
    (hPos : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k)
    (hMin : ∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) w a ≤
        fairnessDivergence hn hmn v rho gamma (B a) w k) :
    ∃ a : Fin n, ∀ i j : Fin n,
      fairnessResidual hn hmn v (B a) i j ≤ gamma := by
  obtain ⟨β, hβ⟩ := exists_common_witness_price_intervals_nonzero
    hn hmn hmod v (simplexWeights rho w) ξ p B hd hEq hPos hNeg
  have hcomp (a i j : Fin n) :
      simplexWeights rho w i * fairnessResidual hn hmn v (B a) i j ≤
        β j - β i := by
    have hα : 0 ≤ simplexWeights rho w i :=
      le_trans (le_of_lt hrho) (rho_le_simplexWeights rho hweight w i)
    have hprice := weighted_fairnessResidual_le_priceEndpoint_gap
      hn hmn hmod v (simplexWeights rho w) ξ p (B a)
      hd (hEq a) i j hα
    have hL := (hβ a j).1
    have hU := (hβ a i).2
    linarith
  exact exists_fairness_witness_of_comparison hn hmn v rho gamma
    hrho hgamma hweight w B β hcomp hMin

end FairDivision.Optimization
