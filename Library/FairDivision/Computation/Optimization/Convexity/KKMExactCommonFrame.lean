import FairDivision.Computation.Optimization.Convexity.KKMArbitraryGap
import FairDivision.Computation.Optimization.Convexity.FiniteCompactApproximation

/-!
# Exact common FE witness family from KKM and compactness

The allocation tuple ranges over a finite type. For each tuple its
admissible simplex-and-dual frame is compact, and the continuous total
duality gap is nonnegative. Arbitrarily small KKM gaps therefore give
one frame with zero gap, preserving interlacing and minimum labels.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem exists_exact_kkm_witness_frame {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (gamma : ℝ) (hgamma : 0 < gamma) :
    ∃ rho : ℝ, 0 < rho ∧ (n : ℝ) * rho < 1 ∧
      ∃ B : Fin n → BalancedAllocation n m,
        ∃ q : stdSimplex ℝ (Fin n) × DualPoint n m,
          q ∈ exactWitnessFrame hn hmn v rho gamma
            (dualBoxRadius v) B ∧
          ∀ a : Fin n,
            balancedDualObjective q.2.1 q.2.2 =
              weightedWelfare v (simplexWeights rho q.1)
                (integralFractional (B a).1) := by
  classical
  haveI : Fintype (BalancedAllocation n m) := Fintype.ofFinite _
  obtain ⟨rho, hrho, hrhoUpper, hApprox⟩ :=
    exists_kkm_frames_with_arbitrarily_small_gap
      hn hmn v gamma hgamma
  let K (B : Fin n → BalancedAllocation n m) :=
    exactWitnessFrame hn hmn v rho gamma (dualBoxRadius v) B
  let gap (B : Fin n → BalancedAllocation n m) :=
    witnessTotalGap v rho B
  have hK (B : Fin n → BalancedAllocation n m) : IsCompact (K B) :=
    exactWitnessFrame_isCompact hn hmn v rho gamma (dualBoxRadius v) B
  have hCont (B : Fin n → BalancedAllocation n m) : Continuous (gap B) :=
    witnessTotalGap_continuous v rho B
  have hNonneg (B : Fin n → BalancedAllocation n m)
      (q : stdSimplex ℝ (Fin n) × DualPoint n m)
      (hq : q ∈ K B) : 0 ≤ gap B q :=
    witnessTotalGap_nonneg hn hmn v rho gamma (dualBoxRadius v) B q hq
  obtain ⟨B, q, hq, hzero⟩ :=
    exists_zero_in_finite_compact_family K hK gap hCont hNonneg
      (fun δ hδ => hApprox δ hδ)
  refine ⟨rho, hrho, hrhoUpper, B, q, hq, ?_⟩
  exact (witnessTotalGap_zero_iff hn hmn v rho gamma
    (dualBoxRadius v) B q hq).mp hzero

end FairDivision.Optimization
