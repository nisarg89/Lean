import FairDivision.Computation.Optimization.Flow.FlowConsolidation
import FairDivision.Computation.Optimization.Convexity.SimplexWeightBounds

/-!
# Consolidating the KKM fairness witnesses

A shared price interval gives one scalar potential `βᵢ + γ αᵢ` for
all witnesses. Positive fairness flow strictly raises this potential.
The abstract ordered-flow lemma then selects a witness whose fairness
residuals are bounded by the tolerance.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- The finite flow-consolidation lemma specialized to balanced fairness
residuals at a common simplex weight. The price endpoint comparison is
expressed by `hcomparison`. -/
theorem exists_fairness_witness_of_comparison {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℝ)
    (rho gamma : ℝ)
    (hrho : 0 < rho) (hgamma : 0 < gamma)
    (hweight : (n : ℝ) * rho < 1)
    (w : stdSimplex ℝ (Fin n))
    (B : Fin n → BalancedAllocation n m)
    (β : Fin n → ℝ)
    (hcomparison : ∀ a i j,
      simplexWeights rho w i * fairnessResidual hn hmn v (B a) i j ≤
        β j - β i)
    (hmin : ∀ a k,
      fairnessDivergence hn hmn v rho gamma (B a) w a ≤
        fairnessDivergence hn hmn v rho gamma (B a) w k) :
    ∃ a : Fin n, ∀ i j,
      fairnessResidual hn hmn v (B a) i j ≤ gamma := by
  let α := simplexWeights rho w
  let F : Fin n → Fin n → Fin n → ℝ :=
    fun a i j => fairnessFlow hn hmn v rho gamma (B a) w i j
  let c : Fin n → ℝ := fun i => β i + gamma * α i
  have hαpos (i : Fin n) : 0 < α i := by
    exact lt_of_lt_of_le hrho (rho_le_simplexWeights rho hweight w i)
  have hinc (a i j : Fin n)
      (hpos : 0 < F a i j) : c i < c j := by
    by_cases hij : i = j
    · simp [F, fairnessFlow, hij] at hpos
    · have harg : 0 < α i * fairnessResidual hn hmn v (B a) i j +
          gamma * (α j - α i) := by
        simp only [F, fairnessFlow, hij, ite_false] at hpos
        exact (lt_max_iff.mp hpos).resolve_right (not_lt.mpr le_rfl)
      have hbound := hcomparison a i j
      dsimp [α, c] at *
      linarith
  have hmin' (a k : Fin n) :
      orderedFlowDivergence F a a ≤
        orderedFlowDivergence F a k := by
    simpa only [F, orderedFlowDivergence, fairnessDivergence] using hmin a k
  obtain ⟨a, hzero⟩ := exists_zero_ordered_flow_witness hn
    (fun a : Fin n => a) F c
    (fun a i j => fairnessFlow_nonneg hn hmn v rho gamma (B a) w i j)
    hinc hmin'
  refine ⟨a, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    have hself : fairnessResidual hn hmn v (B a) i i ≤ 0 := by
      calc
        fairnessResidual hn hmn v (B a) i i ≤
            rawEnvy v (B a).1 i i :=
          fairnessResidual_le_rawEnvy hn hmn v (B a) i i
        _ = 0 := by simp [rawEnvy]
    linarith
  · have harg : α i * fairnessResidual hn hmn v (B a) i j +
        gamma * (α j - α i) ≤ 0 := by
      have hz := hzero i j
      simp only [F, fairnessFlow, hij, ite_false] at hz
      exact (max_eq_right_iff.mp hz)
    have hbound : α i * fairnessResidual hn hmn v (B a) i j ≤
        α i * gamma := by
      have hposj : 0 ≤ gamma * α j :=
        mul_nonneg (le_of_lt hgamma) (le_of_lt (hαpos j))
      nlinarith
    exact le_of_mul_le_mul_left hbound (hαpos i)

end FairDivision.Optimization
