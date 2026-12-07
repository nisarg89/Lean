import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalScalarFullRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelRootReadyRAM
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Mathlib.Tactic

/-!
# Scalar and actual schedule preparation to the physical root handoff

The strengthened scalar program is connected to the exact
`UncopiedRootReady` predicate.  The existing corrected-label contents
are framed, and every remaining bank premise follows from the
initial physical capacities, whose lengths all RAM commands preserve.
The numerical record contains bounded-word inequalities only.

This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPhysicalScalarRootReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPhysicalScalarPipelineRAM
open StrongSpernerPhysicalArrayCapacities
open StrongSpernerParallelRootReadyRAM
open StrongSpernerRotatedReadyPipelineRAM
open StrongSpernerPhysicalRootBankRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerPreparedRawWordRAM
open StrongSpernerBitonicTaskFuel
open StrongSpernerSorterScheduleWords
open FairDivision.FE.RAMArrayLengthPreservation

/-- All intermediate numerical margins used by the fixed scalar and
actual schedule producer.  There is no algorithm or semantic theorem
field in this record. -/
structure ScalarPreparationWordBounds
    {N M originalGates : ℕ}
    (C : StrongSpernerCircuit N M originalGates) (B : ℕ) : Prop where
  wordThirteen : 13 < B
  copies : paperCopyCount N M < B
  decoder : 6 * (M + 1) ^ 2 < B
  gates : originalGates < B
  rawBase : N * unaryDecoderGates M < B
  boundaryBase : N * unaryDecoderGates M + originalGates < B
  fourN : 4 * N < B
  corrected : N * unaryDecoderGates M + originalGates + 4 * N < B
  twiceM : 2 * M < B
  level : Nat.clog 2 (paperCopyCount N M) < B
  power : 2 ^ Nat.clog 2 (paperCopyCount N M) < B
  stack : sortNodes (Nat.clog 2 (paperCopyCount N M)) < B
  schedule : (lowWords (paperCopyCount N M)).length + 1 < B
  twicePurify : 2 * paperPurifyGates N M < B
  twiceUnaryInputs : 2 * (N * M) < B
  wireProduct : (N * M) * (2 * paperPurifyGates N M) < B
  rootWirePrefix : 12 + 2 * (N * M) < B
  rootWires : (12 + (N * M) * 2) +
    (N * M) * (paperPurifyGates N M * 2) < B
  gateProduct : (N * M) * paperPurifyGates N M < B
  rootGatePrefix : 11 + 2 * (N * M) < B
  rootGates : (11 + (N * M) * 2) +
    (N * M) * paperPurifyGates N M < B
  parallelGates : paperCopyCount N M * C.correctedUnaryGates < B
  parallelSlots : 9 * (paperCopyCount N M * C.correctedUnaryGates) < B
  labelWires : C.labelStageWires (paperPurifyGates N M) < B
  labelGates : C.labelStageGates (paperPurifyGates N M) < B
  fiveSteps : 5 * paperSorterSteps (paperCopyCount N M) < B
  sorterRows : N * (5 * paperSorterSteps (paperCopyCount N M)) < B
  finalWires : C.labelStageWires (paperPurifyGates N M) +
    (N * paperSorterSteps (paperCopyCount N M)) * 5 < B
  finalGates : C.labelStageGates (paperPurifyGates N M) +
    (N * paperSorterSteps (paperCopyCount N M)) * 5 < B

/-- Physical scalar preparation establishes exactly the uncopied
root input and complete final sorter setup.  The `label.*` array
values come from the preceding explicit corrected-label command. -/
theorem preparePaperScalars_rootReady_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (h : ScalarPreparationWordBounds C B)
    (σ : Env)
    (hNσ : σ.vars "source.N" = N)
    (hMσ : σ.vars "source.M" = M)
    (hGσ : σ.vars "source.gates" = gates)
    (hLabelσ : LabelBoolGateArrays
      (C.unaryCorrectedLabelCircuit hM) σ)
    (hLengthsσ : ∀ a, (σ.arrs a).length =
      physicalArrayCapacity C (paperPurifyGates N M) a) :
    ∃ τ, Run B preparePaperScalars σ τ (scalarSetupCost N M) ∧
      UncopiedRootReady C hM (paperPurifyGates N M) τ ∧
      SorterPrepared C hN hM (paperPurifyGates N M) τ := by
  let q := paperPurifyGates N M
  let K := paperCopyCount N M
  have hqK : q + 1 = K :=
    paperPurifyGates_add_one N M hN hM
  let ζ := initEnv (physicalArrayCapacity C q) []
  have hLength (a : String) :
      (σ.arrs a).length = (ζ.arrs a).length := by
    rw [hLengthsσ a]
    simp [ζ, initEnv, q]
  have hStack := initial_schedule_stack_lengths C q []
  rw [← hLength "schedule.stack.tag",
    ← hLength "schedule.stack.level",
    ← hLength "schedule.stack.offset"] at hStack
  have hSchedule := initial_schedule_output_lengths C q []
  rw [← hLength "sorter.schedule.low",
    ← hLength "sorter.schedule.high"] at hSchedule
  have hWork := initial_parallel_work_lengths C q []
  rw [← hLength "parallel.kind", ← hLength "parallel.arg0",
    ← hLength "parallel.arg1", ← hLength "sorter.wireMap",
    ← hLength "feedback.selectedWire"] at hWork
  obtain ⟨τ, rScalars, hSorterτ, hNτ, hMτ, hNMτ,
    hqτ, hBaseWiresτ, hBaseCountτ, hRawCountτ,
    hBlockSlotτ, _⟩ :=
    preparePaperScalars_full_run C hN hM σ
      (Nat.lt_trans (by decide : 12 < 13) h.wordThirteen) h.copies h.decoder h.gates
      h.rawBase h.boundaryBase h.fourN h.corrected
      h.twiceM h.level h.power h.stack h.schedule
      h.twicePurify h.twiceUnaryInputs h.wireProduct
      h.rootWirePrefix h.rootWires h.gateProduct
      h.rootGatePrefix h.rootGates h.parallelGates
      h.parallelSlots h.labelWires h.labelGates
      h.fiveSteps h.sorterRows h.finalWires h.finalGates
      hNσ hMσ hGσ
      (by simpa [hqK] using hStack.1)
      (by simpa [hqK] using hStack.2.1)
      (by simpa [hqK] using hStack.2.2)
      (by simpa [hqK] using hSchedule.1)
      (by simpa [hqK] using hSchedule.2)
      (by simpa [hqK] using hWork.2.2.2.1)
      hWork.2.2.2.2
  have hLengthτ (a : String) :
      (τ.arrs a).length = (ζ.arrs a).length :=
    (run_array_length rScalars a).trans (hLength a)
  have hLabelτ : LabelBoolGateArrays
      (C.unaryCorrectedLabelCircuit hM) τ := by
    rcases hLabelσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rScalars.frame_arr "label.kind" (by decide)]; exact hk
    · rw [rScalars.frame_arr "label.arg0" (by decide)]; exact ha0
    · rw [rScalars.frame_arr "label.arg1" (by decide)]; exact ha1
  have hRootτ : RootBankLengths N M q τ := by
    have hRootζ : RootBankLengths N M q ζ := initialRootBankLengths C q []
    simpa only [RootBankLengths, hLengthτ "root.tag0", hLengthτ "root.tag1",
      hLengthτ "root.arity", hLengthτ "root.first", hLengthτ "root.second",
      hLengthτ "root.third"] using hRootζ
  have hPreliminaryτ : PreliminaryBankLengths C q τ := by
    have hPreliminaryζ : PreliminaryBankLengths C q ζ := initialPreliminaryBankLengths C q []
    simpa only [PreliminaryBankLengths, hLengthτ "base.tag0", hLengthτ "base.tag1",
      hLengthτ "base.arity", hLengthτ "base.first", hLengthτ "base.second",
      hLengthτ "base.third"] using hPreliminaryζ
  have hParallelτ := initial_parallel_work_lengths C q []
  rw [← hLengthτ "parallel.kind", ← hLengthτ "parallel.arg0",
    ← hLengthτ "parallel.arg1"] at hParallelτ
  have hInputτ : (τ.arrs "block.inputWire").length =
      (q + 1) * (N * M) := by
    rw [hLengthτ "block.inputWire"]
    change (List.replicate ((q + 1) * (N * M)) 0).length = _
    simp
  have hPreviousτ : (τ.arrs "block.previousWire").length =
      (q + 1) * C.correctedUnaryGates := by
    rw [hLengthτ "block.previousWire"]
    change (List.replicate ((q + 1) * C.correctedUnaryGates) 0).length = _
    simp
  have hCopyτ : τ.vars "sorter.copy.limit" = q + 1 :=
    hSorterτ.2.2.2.2.2.2.1
  have hCorrectedτ : τ.vars "sorter.correctedGates" =
      C.correctedUnaryGates := by
    have hValue := hSorterτ.2.2.2.2.1
    simpa [StrongSpernerCircuit.correctedUnaryGates,
      StrongSpernerCircuit.unaryRawGates] using hValue
  have hReadyτ : UncopiedRootReady C hM q τ := by
    refine ⟨hLabelτ, hCopyτ, hCorrectedτ,
      hParallelτ.1, hParallelτ.2.1, hParallelτ.2.2.1,
      hNτ, hMτ, hNMτ, hqτ, hRootτ, hInputτ,
      hPreliminaryτ, hBaseCountτ, ?_, hBaseWiresτ,
      hPreviousτ, hBlockSlotτ⟩
    simpa [hqK] using hRawCountτ
  exact ⟨τ, rScalars, hReadyτ, hSorterτ⟩

end StrongSpernerPhysicalScalarRootReadyRAM
end FairDivision.FE.Hardness
