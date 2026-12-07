import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerRotatedReadyPipelineRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerPreparedRawWordRAM
import Mathlib.Tactic

/-!
# Preserve final sorter readiness while constructing the physical root

The root, copied input map, and fixed constant references use their own
registers and banks. The final sorter registers, schedule, feedback
array, and empty final source bank are framed through this command.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRotatedReadySorterFrameRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerRotatedReadyPipelineRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerDescriptorCellStoreRAM
open MarketTagArrayPrefix

/-- Every field in the final sorter contract is disjoint from the
root and copied-input writer's mutable names. -/
theorem sorterPrepared_frame
    {N M gates B K : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (q : ℕ) {σ τ : Env}
    (r : Run B produceRotatedBaseInputReady σ τ K)
    (h : SorterPrepared C hN hM q σ) :
    SorterPrepared C hN hM q τ := by
  rcases h with
    ⟨hCoordinate, hRawBase, hOldWires,
      hFiveSteps, hCorrected, hLabelBase,
      hCopyLimit, hStepLimit, hSlotLimit,
      hZero, hWireMap, hSchedule,
      hUnary, hStride, hSelected,
      hFeedbackLimit, hWires, hGates,
      hGateCount⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r.frame_var "sorter.coordinate.limit" (by decide)]
    exact hCoordinate
  · rw [r.frame_var "sorter.rawGateBase" (by decide)]
    exact hRawBase
  · rw [r.frame_var "sorter.oldWires" (by decide)]
    exact hOldWires
  · rw [r.frame_var "sorter.fiveSteps" (by decide)]
    exact hFiveSteps
  · rw [r.frame_var "sorter.correctedGates" (by decide)]
    exact hCorrected
  · rw [r.frame_var "sorter.labelBase" (by decide)]
    exact hLabelBase
  · rw [r.frame_var "sorter.copy.limit" (by decide)]
    exact hCopyLimit
  · rw [r.frame_var "sorter.step.limit" (by decide)]
    exact hStepLimit
  · rw [r.frame_var "sorter.slot.limit" (by decide)]
    exact hSlotLimit
  · rw [r.frame_var "sorter.zero" (by decide)]
    exact hZero
  · rw [r.frame_arr "sorter.wireMap" (by decide)]
    exact hWireMap
  · rcases hSchedule with ⟨hLow, hHigh⟩
    constructor
    · rw [r.frame_arr "sorter.schedule.low" (by decide)]
      exact hLow
    · rw [r.frame_arr "sorter.schedule.high" (by decide)]
      exact hHigh
  · rw [r.frame_var "feedback.unary.limit" (by decide)]
    exact hUnary
  · rw [r.frame_var "feedback.sampleStride" (by decide)]
    exact hStride
  · rw [r.frame_arr "feedback.selectedWire" (by decide)]
    exact hSelected
  · rw [r.frame_var "feedback.i.limit" (by decide)]
    exact hFeedbackLimit
  · rw [r.frame_var "source.wires" (by decide)]
    exact hWires
  · rw [r.frame_var "source.gates" (by decide)]
    exact hGates
  · rw [r.frame_var "source.gate.count" (by decide)]
    exact hGateCount

/-- The final `source.*` bank stays at an empty correct prefix while
the short root and copied input map are produced. -/
theorem finalSorterPrefix_frame
    {N M gates B K : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (q : ℕ)
    {σ τ : Env}
    (r : Run B produceRotatedBaseInputReady σ τ K)
    (h : DescriptorPrefixes
      (freePurifyStrongSpernerSorterCircuit C hM q)
      0 σ) :
    DescriptorPrefixes
      (freePurifyStrongSpernerSorterCircuit C hM q)
      0 τ := by
  intro f
  change PrefixFilled
    (f.table (freePurifyStrongSpernerSorterCircuit C hM q))
    (τ.arrs f.arrayName) 0
  rw [r.frame_arr f.arrayName
    (by cases f <;> decide)]
  exact h f

end StrongSpernerRotatedReadySorterFrameRAM
end FairDivision.FE.Hardness
