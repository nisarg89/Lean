import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PrescribedRhoFrame
import FairDivision.Computation.Optimization.Convexity.ExactWitnessConsolidationNonzero
import FairDivision.Computation.Optimization.Convexity.ExactWitnessConsolidationExact
import FairDivision.Computation.Optimization.Convexity.SimplexWeightBounds
import FairDivision.Computation.Optimization.Duality.ExactDualFPO

/-!
# Approximate fairness with a prescribed positive welfare-weight floor

The fixed-agent algorithm needs a quantitative witness whose supporting
weights all exceed an input-chosen `rho`. The proof follows the Section 3
KKM witness consolidation, using the prescribed-rho exact frame. The
arithmetic choice of `rho` is kept in a separate module.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A strict KKM boundary margin at `rho` yields a balanced integral
allocation with residual at most `gamma`, maximizing a positive weighted
welfare objective whose weights all exceed `rho`.

The original exact interlacing/minimum-flow consolidation proof,
factored once from the numerical choice of the KKM boundary margin. -/
theorem exists_approx_fair_weighted_of_exact_frame {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ) (rho gamma : ℝ)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (B : Fin n → BalancedAllocation n m)
    (q : stdSimplex ℝ (Fin n) × DualPoint n m)
    (hframe : q ∈ exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B)
    (hEq : ∀ a : Fin n, balancedDualObjective q.2.1 q.2.2 =
      weightedWelfare v (simplexWeights rho q.1) (integralFractional (B a).1)) :
    ∃ A : BalancedAllocation n m,
      ∃ α : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        (∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
          weightedWelfare v α x ≤
            weightedWelfare v α (integralFractional A.1)) ∧
        (∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ gamma) := by
  have hd : DualFeasible v (simplexWeights rho q.1) q.2.1 q.2.2 :=
    hframe.1.2.2
  have hMin : ∀ a k : Fin n,
      fairnessDivergence hn hmn v rho gamma (B a) q.1 a ≤
        fairnessDivergence hn hmn v rho gamma (B a) q.1 k :=
    hframe.2.1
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
  let α : Fin n → ℝ := simplexWeights rho q.1
  have hαfloor (i : Fin n) : rho ≤ α i :=
    rho_le_simplexWeights rho hrhoUpper q.1 i
  have hαsum : (∑ i : Fin n, α i) = 1 := by
    dsimp [α, simplexWeights]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, q.1.2.2,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hmax (x : Fin n → Fin m → ℝ) (hx : IsBalancedFractional x) :
      weightedWelfare v α x ≤
        weightedWelfare v α (integralFractional (B a).1) := by
    have h := weightedWelfare_le_balancedDual v α q.2.1 q.2.2
      x hx hd
    rw [hEq a] at h
    exact h
  exact ⟨B a, α, hαfloor, hαsum, hmax, hres⟩


theorem exists_approx_fair_weighted_at_rho {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ) (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hrhoUpper : (n : ℝ) * rho < 1)
    (hbase :
      (n : ℝ) * (2 * rho * valueL1Bound v) <
        gamma * (1 / (n : ℝ) - rho) -
          4 * rho * valueL1Bound v) :
    ∃ A : BalancedAllocation n m,
      ∃ α : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        (∀ x : Fin n → Fin m → ℝ, IsBalancedFractional x →
          weightedWelfare v α x ≤
            weightedWelfare v α (integralFractional A.1)) ∧
        (∀ i j : Fin n, fairnessResidual hn hmn v A i j ≤ gamma) := by
  obtain ⟨B,q,hframe,hEq⟩ :=
    exists_exact_kkm_witness_frame_at_rho hn hmn v rho gamma
      hrho hgamma hrhoUpper hbase
  exact exists_approx_fair_weighted_of_exact_frame hn hmn v rho gamma
    hrho hgamma hrhoUpper B q hframe hEq

end FairDivision.FE
