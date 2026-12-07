import FairDivision.Computation.Optimization.Prices.CommonWitnessIntervalsExact
import FairDivision.Computation.Optimization.Prices.FairnessConsolidation

/-!
# Consolidating exact FE witnesses under exact balance

The common exact-balance intervals and mandatory-removal dual comparison
feed the same ordered-flow consolidation lemma as the short-bundle case.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_fair_exact_witness_exact {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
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
    (hPos : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest p (bundle (B a).1 i) (k + 2) -
          finitePrefixBest p (bundle (B a).1 i) (k + 1) ≤
        finitePrefixBest p (bundle (B b).1 i) (k + 1) -
          finitePrefixBest p (bundle (B b).1 i) k)
    (hNeg : ∀ a b i : Fin n, ∀ k < m / n - 1,
      finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 2) -
          finitePrefixBest (fun g => -p g) (bundle (B b).1 i) (k + 1) ≤
        finitePrefixBest (fun g => -p g) (bundle (B a).1 i) (k + 1) -
          finitePrefixBest (fun g => -p g) (bundle (B a).1 i) k)
    (hMin : ∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) w a ≤
        fairnessDivergence hn hmn v rho gamma (B a) w k) :
    ∃ a : Fin n, ∀ i j : Fin n,
      fairnessResidual hn hmn v (B a) i j ≤ gamma := by
  obtain ⟨β, hβ⟩ := exists_common_witness_price_intervals_exact
    hn hmn hmod p B hPos hNeg
  have hcomp (a i j : Fin n) :
      simplexWeights rho w i * fairnessResidual hn hmn v (B a) i j ≤
        β j - β i := by
    have hα : 0 ≤ simplexWeights rho w i :=
      le_trans (le_of_lt hrho) (rho_le_simplexWeights rho hweight w i)
    have hprice := weighted_fairnessResidual_le_exact_price_gap
      hn hmn hmod v (simplexWeights rho w) ξ p (B a)
      hd (hEq a) i j hα
    have hNonemptyJ := balanced_bundle_nonempty hn hmn
      (B a).1 (B a).2 j
    have hNonemptyI := balanced_bundle_nonempty hn hmn
      (B a).1 (B a).2 i
    have hL :
        ((∑ x ∈ bundle (B a).1 j, p x) -
          (bundle (B a).1 j).sup' hNonemptyJ p) ≤ β j := by
      simpa [exactPriceLower, hNonemptyJ] using (hβ a j).1
    have hU : β i ≤
        ((∑ x ∈ bundle (B a).1 i, p x) -
          (bundle (B a).1 i).inf' hNonemptyI p) := by
      simpa [exactPriceUpper, hNonemptyI] using (hβ a i).2
    linarith
  exact exists_fairness_witness_of_comparison hn hmn v rho gamma
    hrho hgamma hweight w B β hcomp hMin

end FairDivision.Optimization
