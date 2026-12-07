import FairDivision.Markets.HyllandZeckhauser.Support.HardnessFloorCompletion

/-!
# Integral PO after replication

This is the mathematical content of manuscript Lemma
`lem:replicated-integral-po`: an ordinary PO allocation of `Q` copied goods
induces a matching-market allocation on the original good types for which no
alternative improves every agent by more than `2A/Q`. The equivalent
supremum notation `t*(x) ≤ 2A/Q` is connected in a later module.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The manuscript's quantitative PO consequence, in a pointwise form that
does not yet require existence of the maximum defining `t*`. -/
theorem replicated_integral_po_common_improvement_bound
    {A Q : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (w : Fin A → Fin A → ℝ)
    (hw : ∀ i g, 0 ≤ w i g ∧ w i g ≤ 1)
    (B : ReplicatedAssignment A Q)
    (hPO : IsReplicatedPO w B) :
    CommonImprovementAtMost (2 * A / Q) w (aggregateCopies B) := by
  have hstrong := commonImprovementAtMost_of_replicatedPO_and_rounding
    hA hQ w B hPO (hasReplicatedRounding_of_unitValues w hw)
  intro y hy
  obtain ⟨i, hi⟩ := hstrong y hy
  refine ⟨i, le_trans hi ?_⟩
  have hQreal : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hAnonneg : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hnonneg : 0 ≤ (A : ℝ) / Q :=
    div_nonneg hAnonneg (le_of_lt hQreal)
  calc
    (A : ℝ) / Q ≤ (A : ℝ) / Q + (A : ℝ) / Q :=
      le_add_of_nonneg_right hnonneg
    _ = 2 * A / Q := by ring

end FairDivision.FE.Hardness
