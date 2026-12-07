import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.FinitePriceComparison
import BalancedEF1fPO.Proofs.Manuscript.Verification.Flow.FiniteFlowIntegerExtraction

/-!
# Exact FE fairness from finite common witnesses

For a nonzero balanced remainder, this composes the manuscript's signed
interlacing, `3δ` dual comparison, acyclic shifted-flow argument, and
integer extraction. Its hypotheses are the common finite KKM witnesses;
producing them effectively is a separate computational obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- One finite KKM witness family contains an exactly fair allocation
when the valuations are integer and the finite parameters fit below one. -/
theorem exists_integer_fair_of_finite_witnesses_nonzero {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m) (hmod : m % n ≠ 0)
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
  obtain ⟨β, hβ⟩ := exists_common_finite_price_comparison_nonzero
    hn hmn hmod (fun i g => (v i g : ℝ)) α ξ p B hd
    (fun i => le_trans hρ.le (hα i)) δ hδ hGap hPos hNeg
  exact exists_integer_fair_witness_of_finite_flow
    hn hmn v B α β γ δ ρ hγ hδ hρ hα hsmall hβ hmin

end FairDivision.FE
