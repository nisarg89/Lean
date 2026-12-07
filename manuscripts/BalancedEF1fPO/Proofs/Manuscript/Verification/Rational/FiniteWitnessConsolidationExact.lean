import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.FinitePriceComparisonExact
import BalancedEF1fPO.Proofs.Manuscript.Verification.Flow.FiniteFlowIntegerExtraction

/-!
# Exact-balance FE fairness from finite common witnesses

With divisible item count, the two mandatory deletions cancel every
row-potential charge. The common finite witnesses therefore give exact
integer fairness and the stronger swap-EF comparison after extraction.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

theorem exists_integer_fair_of_finite_witnesses_exact {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n = 0)
    (v : Fin n → Fin m → ℤ)
    (α ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (B : Fin n → BalancedAllocation n m)
    (hd : DualFeasible (fun i g => (v i g : ℝ)) α ξ p)
    (γ δ ρ : ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hα : ∀ i, ρ ≤ α i)
    (hsmall : γ + 4 * δ / ρ < 1)
    (hGap : ∀ a : Fin n, balancedDualObjective ξ p -
      weightedWelfare (fun i g => (v i g : ℝ)) α
        (integralFractional (B a).1) ≤ δ)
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
    (hmin : ∀ a k,
      orderedFlowDivergence
        (shiftedFairnessFlow α
          (fun X i j => fairnessResidual hn hmn
            (fun i g => (v i g : ℝ)) X i j) γ δ)
        (B a) a ≤
      orderedFlowDivergence
        (shiftedFairnessFlow α
          (fun X i j => fairnessResidual hn hmn
            (fun i g => (v i g : ℝ)) X i j) γ δ)
        (B a) k) :
    ∃ a : Fin n, ∀ i j,
      fairnessResidual hn hmn
        (fun i g => (v i g : ℝ)) (B a) i j ≤ 0 := by
  obtain ⟨β, hβ⟩ := exists_common_finite_price_comparison_exact
    hn hmn hmod (fun i g => (v i g : ℝ)) α ξ p B hd
    (fun i => le_trans hρ.le (hα i)) δ hGap hPos hNeg
  have hβ3 (a i j : Fin n) :
      α i * fairnessResidual hn hmn
        (fun i g => (v i g : ℝ)) (B a) i j ≤
        β j - β i + 3 * δ := by
    have h := hβ a i j
    linarith
  exact exists_integer_fair_witness_of_finite_flow
    hn hmn v B α β γ δ ρ hγ hδ hρ hα hsmall hβ3 hmin


end FairDivision.FE
