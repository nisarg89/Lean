import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteValueReplacementComputable
import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackRepairValues
import Mathlib.Tactic

/-!
# Executable companion repair for StrongSperner answer extraction

The paper's proof repairs old companion values to recover the
preliminary free-root cycles. The semantic repair used classical
choice to locate a companion. Here the same `N*M` companions are
searched by a finite index; the resulting value function is equal to
the semantic repair at every wire.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A finite-search implementation of the paper's old-companion
value repair. -/
def StrongSpernerCircuit.repairedSorterValueFin
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue :=
  replaceWireValuesFin value
    (fun t : Fin (N * M) =>
      C.feedbackCompanion (finProdFinEquiv.symm t))
    (fun t : Fin (N * M) =>
      repairedCompanion
        (value (C.feedbackRoot (finProdFinEquiv.symm t))))

/-- The executable companion repair agrees with the semantic repair
used throughout the selection proof. -/
theorem StrongSpernerCircuit.repairedSorterValueFin_eq
    {N M gates q : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (value : Fin (C.labelStageWires q +
      (N * paperSorterSteps (q + 1)) * 5) → PureValue) :
    C.repairedSorterValueFin value =
      C.repairedSorterValue value := by
  let address : Fin (N * M) →
      Fin (C.labelStageWires q +
        (N * paperSorterSteps (q + 1)) * 5) :=
    fun t => C.feedbackCompanion (finProdFinEquiv.symm t)
  let replacement : Fin (N * M) → PureValue :=
    fun t => repairedCompanion
      (value (C.feedbackRoot (finProdFinEquiv.symm t)))
  have haddr : Function.Injective address := by
    intro x y hxy
    apply finProdFinEquiv.symm.injective
    exact C.feedbackCompanion_injective hxy
  change replaceWireValuesFin value address replacement =
    replaceWireValues value C.feedbackCompanion
      (fun i => repairedCompanion (value (C.feedbackRoot i)))
  funext v
  by_cases h : ∃ i : Fin N × Fin M,
      C.feedbackCompanion i = v
  · obtain ⟨i, hi⟩ := h
    have ht : address (finProdFinEquiv i) = v := by
      simpa only [address, Equiv.symm_apply_apply] using hi
    calc
      replaceWireValuesFin value address replacement v =
          replacement (finProdFinEquiv i) := by
        rw [← ht]
        exact replaceWireValuesFin_at value address
          replacement haddr (finProdFinEquiv i)
      _ = repairedCompanion (value (C.feedbackRoot i)) := by
        simp only [replacement, Equiv.symm_apply_apply]
      _ = replaceWireValues value C.feedbackCompanion
          (fun j => repairedCompanion
            (value (C.feedbackRoot j))) v := by
        rw [← hi]
        exact (replaceWireValues_at value
          C.feedbackCompanion
          (fun j => repairedCompanion
            (value (C.feedbackRoot j)))
          C.feedbackCompanion_injective i).symm
  · have haway : ∀ t : Fin (N * M), address t ≠ v := by
      intro t ht
      exact h ⟨finProdFinEquiv.symm t, ht⟩
    have haway' : ∀ i : Fin N × Fin M,
        C.feedbackCompanion i ≠ v := by
      intro i hi
      exact h ⟨i, hi⟩
    calc
      replaceWireValuesFin value address replacement v = value v :=
        replaceWireValuesFin_away value address replacement
          v haway
      _ = replaceWireValues value C.feedbackCompanion
          (fun i => repairedCompanion
            (value (C.feedbackRoot i))) v :=
        (replaceWireValues_away value C.feedbackCompanion
          (fun i => repairedCompanion
            (value (C.feedbackRoot i))) v haway').symm

end FairDivision.FE.Hardness
