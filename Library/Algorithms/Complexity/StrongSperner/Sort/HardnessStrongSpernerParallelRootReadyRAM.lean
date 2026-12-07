import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedToParallelRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerRotatedReadyPipelineRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPreparedRawWordRAM
import Mathlib.Tactic

/-!
# Physical corrected-label copying to the root/raw-source handoff

After scalar and schedule setup, this command fills the distinct
parallel Boolean bank.  Its output is the exact input contract of
the physical root/map/raw-word producer.  The root, preliminary,
feedback, and final source arrays are retained through their ordinary
frame properties; no table contents are supplied as an adapter.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelRootReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedToParallelRAM
open StrongSpernerRotatedReadyPipelineRAM
open StrongSpernerPhysicalRootBankRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerSorterStepLoadRAM

private def baseWires (N M q : ℕ) : ℕ :=
  (12 + (N * M) * 2) + (N * M) * (q * 2)
private def baseGates (N M q : ℕ) : ℕ :=
  (11 + (N * M) * 2) + (N * M) * q

/-- The physical root writer's input before the corrected label has
been copied into `parallel.*`.  All arrays besides `label.*` still
carry only capacity assumptions at this stage. -/
def UncopiedRootReady
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ) (σ : Env) : Prop :=
  LabelBoolGateArrays (C.unaryCorrectedLabelCircuit hM) σ ∧
  σ.vars "sorter.copy.limit" = q + 1 ∧
  σ.vars "sorter.correctedGates" = C.correctedUnaryGates ∧
  (σ.arrs "parallel.kind").length = (q + 1) * C.correctedUnaryGates ∧
  (σ.arrs "parallel.arg0").length = (q + 1) * C.correctedUnaryGates ∧
  (σ.arrs "parallel.arg1").length = (q + 1) * C.correctedUnaryGates ∧
  σ.vars "source.N" = N ∧
  σ.vars "source.M" = M ∧
  σ.vars "paper.nm" = N * M ∧
  σ.vars "paper.q" = q ∧
  RootBankLengths N M q σ ∧
  (σ.arrs "block.inputWire").length = (q + 1) * (N * M) ∧
  PreliminaryBankLengths C q σ ∧
  σ.vars "base.gate.count" = baseGates N M q ∧
  σ.vars "raw.gate.count" = (q + 1) * C.correctedUnaryGates ∧
  σ.vars "block.baseWires" = baseWires N M q ∧
  (σ.arrs "block.previousWire").length = (q + 1) * C.correctedUnaryGates ∧
  σ.vars "block.slot.count" = 9

/-- Actual parallel production establishes the root writer's exact
readiness predicate while preserving the final sorting setup. -/
theorem copyCorrectedParallel_rootReady_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M) (q : ℕ)
    (hCopy : ParallelCopyWordBounds C hM q B) :
    Spec B
      (fun σ => UncopiedRootReady C hM q σ ∧
        SorterPrepared C hN hM q σ)
      setupAndCopyCorrectedParallel
      (fun σ τ => RotatedBaseInputReady C hM q τ ∧
        SorterPrepared C hN hM q τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (6 + (((58 * C.correctedUnaryGates + 10) + 4) *
        (q + 1) + 6)) := by
  intro σ ⟨hReadyσ, hSorterσ⟩
  rcases hReadyσ with ⟨hLabelσ, hCopyσ, hCorrectedσ,
    hKindLengthσ, hArg0Lengthσ, hArg1Lengthσ,
    hNσ, hMσ, hNMσ, hqσ, hRootLengthsσ,
    hInputLengthσ, hPreliminaryLengthsσ,
    hBaseCountσ, hRawCountσ, hBaseWiresσ,
    hPreviousLengthσ, hSlotCountσ⟩
  obtain ⟨τ, rCopy, hParallelτ, _, hinτ, houtτ⟩ :=
    (setupAndCopyCorrectedParallel_spec C hM q hCopy)
      σ ⟨hLabelσ, hCopyσ, hNMσ, hCorrectedσ,
        hKindLengthσ, hArg0Lengthσ, hArg1Lengthσ⟩
  have hReadyτ : RotatedBaseInputReady C hM q τ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hParallelτ,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCopy.frame_var "source.N" (by decide)]
      exact hNσ
    · rw [rCopy.frame_var "source.M" (by decide)]
      exact hMσ
    · rw [rCopy.frame_var "paper.nm" (by decide)]
      exact hNMσ
    · rw [rCopy.frame_var "paper.q" (by decide)]
      exact hqσ
    · rcases hRootLengthsσ with ⟨h0, h1, ha, hu, hv, hw⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rCopy.frame_arr "root.tag0" (by decide)]; exact h0
      · rw [rCopy.frame_arr "root.tag1" (by decide)]; exact h1
      · rw [rCopy.frame_arr "root.arity" (by decide)]; exact ha
      · rw [rCopy.frame_arr "root.first" (by decide)]; exact hu
      · rw [rCopy.frame_arr "root.second" (by decide)]; exact hv
      · rw [rCopy.frame_arr "root.third" (by decide)]; exact hw
    · rw [rCopy.frame_arr "block.inputWire" (by decide)]
      exact hInputLengthσ
    · rcases hPreliminaryLengthsσ with ⟨h0, h1, ha, hu, hv, hw⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rCopy.frame_arr "base.tag0" (by decide)]; exact h0
      · rw [rCopy.frame_arr "base.tag1" (by decide)]; exact h1
      · rw [rCopy.frame_arr "base.arity" (by decide)]; exact ha
      · rw [rCopy.frame_arr "base.first" (by decide)]; exact hu
      · rw [rCopy.frame_arr "base.second" (by decide)]; exact hv
      · rw [rCopy.frame_arr "base.third" (by decide)]; exact hw
    · rw [rCopy.frame_var "base.gate.count" (by decide)]
      exact hBaseCountσ
    · rw [rCopy.frame_var "raw.gate.count" (by decide)]
      exact hRawCountσ
    · rw [rCopy.frame_var "block.baseWires" (by decide)]
      exact hBaseWiresσ
    · rw [rCopy.frame_arr "block.previousWire" (by decide)]
      exact hPreviousLengthσ
    · rw [rCopy.frame_var "block.slot.count" (by decide)]
      exact hSlotCountσ
  have hSorterτ : SorterPrepared C hN hM q τ := by
    rcases hSorterσ with ⟨hCoordinate, hRawBase, hOldWires,
      hFiveSteps, hCorrected, hLabelBase, hCopyLimit,
      hStepLimit, hSlotLimit, hZero, hWireMap, hSchedule,
      hUnary, hStride, hSelected, hFeedbackLimit,
      hWires, hGates, hGateCount⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCopy.frame_var "sorter.coordinate.limit" (by decide)]
      exact hCoordinate
    · rw [rCopy.frame_var "sorter.rawGateBase" (by decide)]
      exact hRawBase
    · rw [rCopy.frame_var "sorter.oldWires" (by decide)]
      exact hOldWires
    · rw [rCopy.frame_var "sorter.fiveSteps" (by decide)]
      exact hFiveSteps
    · rw [rCopy.frame_var "sorter.correctedGates" (by decide)]
      exact hCorrected
    · rw [rCopy.frame_var "sorter.labelBase" (by decide)]
      exact hLabelBase
    · rw [rCopy.frame_var "sorter.copy.limit" (by decide)]
      exact hCopyLimit
    · rw [rCopy.frame_var "sorter.step.limit" (by decide)]
      exact hStepLimit
    · rw [rCopy.frame_var "sorter.slot.limit" (by decide)]
      exact hSlotLimit
    · rw [rCopy.frame_var "sorter.zero" (by decide)]
      exact hZero
    · rw [rCopy.frame_arr "sorter.wireMap" (by decide)]
      exact hWireMap
    · rcases hSchedule with ⟨hLow, hHigh⟩
      constructor
      · rw [rCopy.frame_arr "sorter.schedule.low" (by decide)]
        exact hLow
      · rw [rCopy.frame_arr "sorter.schedule.high" (by decide)]
        exact hHigh
    · rw [rCopy.frame_var "feedback.unary.limit" (by decide)]
      exact hUnary
    · rw [rCopy.frame_var "feedback.sampleStride" (by decide)]
      exact hStride
    · rw [rCopy.frame_arr "feedback.selectedWire" (by decide)]
      exact hSelected
    · rw [rCopy.frame_var "feedback.i.limit" (by decide)]
      exact hFeedbackLimit
    · rw [rCopy.frame_var "source.wires" (by decide)]
      exact hWires
    · rw [rCopy.frame_var "source.gates" (by decide)]
      exact hGates
    · rw [rCopy.frame_var "source.gate.count" (by decide)]
      exact hGateCount
  exact ⟨τ, rCopy, hReadyτ, hSorterτ, hinτ, houtτ⟩

end StrongSpernerParallelRootReadyRAM
end FairDivision.FE.Hardness
