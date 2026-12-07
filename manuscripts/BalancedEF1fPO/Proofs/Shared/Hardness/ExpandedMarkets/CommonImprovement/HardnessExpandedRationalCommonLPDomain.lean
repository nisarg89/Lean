import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPCast
import Mathlib.Tactic

/-!
# Feasibility and boundedness of the exact common-gain LP

The incumbent matching is a feasible zero-gain point. Every feasible
submatching has common gain at most the manuscript's supremum, so the
exact rational LP solver cannot return infeasible or unbounded.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476.LinearProgram Lax109476.RationalCertificates

/-- A real structured vector can be packed into the exact solver's
finite coordinate order. -/
noncomputable def packReal {A : ℕ}
    (z : CommonLPVar A → ℝ) :
    Fin (Fintype.card (CommonLPVar A)) → ℝ :=
  fun j => z ((varEquiv A).symm j)

theorem structuredVector_packReal {A : ℕ}
    (z : CommonLPVar A → ℝ) :
    structuredVector (packReal z) = z := by
  funext v
  simp [structuredVector, packReal]

/-- A feasible common-LP structured point satisfies the exact
maximization program's real inequalities. -/
theorem feasible_packReal {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (z : CommonLPVar A → ℝ)
    (hrows : ∀ r : CommonLPRow A,
      commonLP_b
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ)) r ≤
        ∑ v : CommonLPVar A,
          commonLP_A (fun i g => (w i g : ℝ)) r v * z v)
    (hz : ∀ v, 0 ≤ z v) :
    PrimalFeasible (toReal (program w x)) (packReal z) := by
  constructor
  · intro j
    exact hz ((varEquiv A).symm j)
  · intro j
    let r : CommonLPRow A := (rowEquiv A).symm j
    have hj : j = (rowEquiv A) r := by simp [r]
    rw [hj]
    have hrow := rowValue_toReal_eq w x (packReal z) r
    have hb := bound_cast w x r
    have hcon := hrows r
    simp only [structuredVector_packReal] at hrow
    have hbProgram : (toReal (program w x)).b ((rowEquiv A) r) =
        -commonLP_b (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) r := by
      simpa only [toReal, program, Equiv.symm_apply_apply] using hb
    rw [hrow, hbProgram]
    linarith

/-- The exact common-gain LP has a real feasible point. -/
theorem program_real_feasible {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    IsFeasible (toReal (program w x)) := by
  obtain ⟨z, hrows, hz⟩ :=
    commonLP_feasible_baseline
      (fun i g => (w i g : ℝ))
      (fun i g => (x i g : ℝ)) hx
  exact ⟨packReal z,
    feasible_packReal w x z hrows hz⟩

/-- Its real objective is bounded by the finite common-gain supremum. -/
theorem program_real_bounded {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ))) :
    IsBoundedAbove (toReal (program w x)) := by
  let wr : Fin A → Fin A → ℝ :=
    fun i g => (w i g : ℝ)
  let xr : Fin A → Fin A → ℝ :=
    fun i g => (x i g : ℝ)
  refine ⟨commonGainSup wr xr, ?_⟩
  intro z hz
  let zs := structuredVector z
  have hnonneg : ∀ v, 0 ≤ zs v := by
    intro v
    exact hz.1 ((varEquiv A) v)
  have hrows : ∀ r : CommonLPRow A,
      commonLP_b wr xr r ≤
        ∑ v : CommonLPVar A,
          commonLP_A wr r v * zs v := by
    intro r
    have hr := hz.2 ((rowEquiv A) r)
    rw [rowValue_toReal_eq] at hr
    have hb := bound_cast w x r
    have hbProgram : (toReal (program w x)).b ((rowEquiv A) r) =
        -commonLP_b (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) r := by
      simpa only [toReal, program, Equiv.symm_apply_apply] using hb
    rw [hbProgram] at hr
    linarith
  have hbound := commonLP_lowerBound hA wr xr
    hw hx zs hrows hnonneg
  rw [commonLP_cost_eq] at hbound
  rw [primalValue_toReal_eq]
  simpa only [neg_neg, zs] using (neg_le.mp hbound)


/-- The explicit common-gain upper bound for every real feasible
point of the exact rational program. -/
theorem program_real_value_le_sup {A : ℕ}
    (hA : 0 < A)
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g,
      0 ≤ (w i g : ℝ) ∧ (w i g : ℝ) ≤ 1)
    (hx : IsMatchingFractional
      (fun i g => (x i g : ℝ)))
    (z : Fin (Fintype.card (CommonLPVar A)) → ℝ)
    (hz : PrimalFeasible (toReal (program w x)) z) :
    primalValue (toReal (program w x)) z ≤
      commonGainSup
        (fun i g => (w i g : ℝ))
        (fun i g => (x i g : ℝ)) := by
  let wr : Fin A → Fin A → ℝ := fun i g => (w i g : ℝ)
  let xr : Fin A → Fin A → ℝ := fun i g => (x i g : ℝ)
  let zs := structuredVector z
  have hnonneg : ∀ v, 0 ≤ zs v := by
    intro v
    exact hz.1 ((varEquiv A) v)
  have hrows : ∀ r : CommonLPRow A,
      commonLP_b wr xr r ≤
        ∑ v : CommonLPVar A,
          commonLP_A wr r v * zs v := by
    intro r
    have hr := hz.2 ((rowEquiv A) r)
    rw [rowValue_toReal_eq] at hr
    have hb := bound_cast w x r
    have hbProgram : (toReal (program w x)).b ((rowEquiv A) r) =
        -commonLP_b (fun i g => (w i g : ℝ)) (fun i g => (x i g : ℝ)) r := by
      simpa only [toReal, program, Equiv.symm_apply_apply] using hb
    rw [hbProgram] at hr
    linarith
  have hbound := commonLP_lowerBound hA wr xr
    hw hx zs hrows hnonneg
  rw [commonLP_cost_eq] at hbound
  rw [primalValue_toReal_eq]
  simpa only [neg_neg, zs] using (neg_le.mp hbound)

end RationalCommonLP
end FairDivision.FE.Hardness
