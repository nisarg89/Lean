import BalancedEF1fPO.Proofs.Shared.Verification.Flow.FiniteFlowConsolidation
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.IntegerResidual

/-!
# Exact integer fairness from the finite-slack flow

This is the final scalar step of the FE membership argument. A common
minimum-divergence label gives one allocation with weighted residual at
most `γ αᵢ + 4δ`. The lower weight bound and the strict slack budget make
every residual less than one. Integer-valued residuals are then nonpositive.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A positive welfare weight converts the finite weighted estimate into
a strict unit residual bound. -/
theorem residual_lt_one_of_weighted_bound
    (ρ γ δ α f : ℝ)
    (hρ : 0 < ρ) (hα : ρ ≤ α)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hsmall : γ + 4 * δ / ρ < 1)
    (hbound : α * f ≤ γ * α + 4 * δ) :
    f < 1 := by
  have hαpos : 0 < α := lt_of_lt_of_le hρ hα
  have hγlt : γ < 1 := by
    have hfrac : 0 ≤ 4 * δ / ρ := div_nonneg (by positivity) hρ.le
    linarith
  have hmargin : 4 * δ < (1 - γ) * ρ := by
    have hfrac : 4 * δ / ρ < 1 - γ := by linarith
    exact (div_lt_iff₀ hρ).mp hfrac
  have hnonneg : 0 ≤ (1 - γ) * (α - ρ) :=
    mul_nonneg (by linarith) (by linarith)
  have hbelow : α * f < α := by
    nlinarith [hbound, hmargin, hnonneg]
  by_contra hnot
  have hf : 1 ≤ f := le_of_not_gt hnot
  have hprod := mul_le_mul_of_nonneg_left hf hαpos.le
  nlinarith

/-- At a common finite label point, integer singleton values make all
fairness comparisons exact for one selected allocation. -/
theorem exists_integer_fair_witness_of_finite_flow {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℤ)
    (B : Fin n → BalancedAllocation n m)
    (α β : Fin n → ℝ) (γ δ ρ : ℝ)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hα : ∀ i, ρ ≤ α i)
    (hsmall : γ + 4 * δ / ρ < 1)
    (hinterval : ∀ a i j,
      α i * fairnessResidual hn hmn
        (fun i g => (v i g : ℝ)) (B a) i j ≤ β j - β i + 3 * δ)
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
  obtain ⟨a, ha⟩ := exists_finite_slack_witness hn B α β
    (fun X i j => fairnessResidual hn hmn
      (fun i g => (v i g : ℝ)) X i j)
    γ δ hγ hδ
    (fun i => le_trans hρ.le (hα i)) hinterval hmin
  refine ⟨a, ?_⟩
  intro i j
  apply integer_fairnessResidual_nonpos_of_lt_one hn hmn v (B a) i j
  exact residual_lt_one_of_weighted_bound ρ γ δ (α i)
    (fairnessResidual hn hmn
      (fun i g => (v i g : ℝ)) (B a) i j)
    hρ (hα i) hγ hδ hsmall (ha i j)

end FairDivision.FE
