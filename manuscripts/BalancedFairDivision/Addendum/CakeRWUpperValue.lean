import BalancedFairDivision.Addendum.CakeQueryUpper
import BalancedFairDivision.Addendum.CakeQueryLowerHeadlineStatement

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeRWUpperValue

open MeasureTheory Set CakeQueryModel CakeQueryUpper

/-- The value of the union of an agent's closed slots is the sum of their query values. -/
theorem measureReal_eq_shareValue {Agent : Type*} [DecidableEq Agent] {slots : ℕ}
    (label : Fin slots → Agent) (cuts : Fin (slots + 1) → Point) (hmono : Monotone cuts)
    (valuation : Valuation) (agent : Agent) :
    valuation.measure.real
      (⋃ slot ∈ owned label agent, Icc (cuts (leftCut slot) : ℝ) (cuts (rightCut slot) : ℝ)) =
      shareValue label cuts valuation agent := by
  let interval (slot : Fin slots) : Set ℝ :=
    Icc (cuts (leftCut slot) : ℝ) (cuts (rightCut slot) : ℝ)
  have forward {i j : Fin slots} (hij : i < j) :
      AEDisjoint valuation.measure (interval i) (interval j) := by
    have hcut : rightCut i ≤ leftCut j := by
      apply Fin.le_iff_val_le_val.mpr
      exact Nat.succ_le_of_lt (Fin.lt_iff_val_lt_val.mp hij)
    have hsep : (cuts (rightCut i) : ℝ) ≤ (cuts (leftCut j) : ℝ) := hmono hcut
    apply measure_mono_null (t := {(cuts (rightCut i) : ℝ)}) _ (measure_singleton _)
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1.2 (hsep.trans hx.2.1))
  exact measureReal_biUnion_finset₀ (s := owned label agent) (f := interval)
    (μ := valuation.measure)
    (fun i _ j _ hij =>
      (lt_or_gt_of_ne hij).elim (fun h => forward h) (fun h => (forward h).symm))
    (fun _ _ => measurableSet_Icc.nullMeasurableSet)
    (fun _ _ => measure_ne_top _ _)

/-- A common slot-sum value gives envy-freeness for an identical valuation profile. -/
theorem isEnvyFree_of_common_shareValue {n slots : ℕ}
    (label : Fin slots → Fin n) (cuts : Fin (slots + 1) → Point) (hmono : Monotone cuts)
    (valuation : Valuation) {profile : Profile (Fin n)}
    (hidentical : ∀ i, profile i = valuation) {division : CakeQueryLowerHeadline.Division n}
    (hdivision : ∀ i, division i =
      ⋃ slot ∈ owned label i, Icc (cuts (leftCut slot) : ℝ) (cuts (rightCut slot) : ℝ))
    {common : ℝ} (hcommon : ∀ i, shareValue label cuts valuation i = common) :
    CakeQueryLowerHeadline.IsEnvyFree profile division := by
  intro i j
  simp only [hidentical i, hdivision, measureReal_eq_shareValue label cuts hmono valuation,
    hcommon, le_refl]

end FairDivision.BF.Addendum.CakeRWUpperValue
