import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerPhysicalDecoderPipelineRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelScalarSetupRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedLabelTablePipelineRAM
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerPhysicalArrayCapacities
import Mathlib.Tactic

/-!
# Physical decoder-to-corrected-label descriptor handoff

The corrected label table consumes the immutable decoder bank and
binary-output lookup table. Its own scalar setup is a fixed command;
the original source arrays and the long label capacities are framed
through that setup.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDecoderToCorrectedLabelRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedLabelScalarSetupRAM
open StrongSpernerPhysicalDecoderPipelineRAM
open StrongSpernerThresholdDecoderBounds
open StrongSpernerCorrectedLabelTablePipelineRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerRawDescriptorFinish
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerRawGateArraysRAM
open StrongSpernerThresholdDecoderScalarHandoffRAM

private def rawBase (N M : ℕ) : ℕ :=
  N * unaryDecoderGates M

/-- The physical label-bank capacity is exactly the number of
gates emitted by the corrected-label table command. -/
theorem correctedLabelGateCount_exact
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    C.correctedUnaryGates =
      N * unaryDecoderGates M + gates + N * 4 := rfl

/-- One fixed setup followed by the three corrected-label table
passes. -/
def setupAndProduceCorrectedLabel : Com :=
  .seq setupCorrectedLabelScalars
    produceCorrectedLabelTable

structure CorrectedLabelWordBounds
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (B : ℕ) : Prop where
  wordNine : 9 < B
  coordinate : N < B
  unary : M < B
  binaryInputs : N * Nat.size M < B
  unaryInputs : N * M < B
  decoder : unaryDecoderGates M < B
  rawBaseBound : N * unaryDecoderGates M < B
  gateBound : gates < B
  boundaryBase : N * unaryDecoderGates M + gates < B
  fourN : 4 * N < B
  corrected :
    N * unaryDecoderGates M + gates + N * 4 < B
  threshold : unaryDecoderThresholdGates M < B
  twiceM : 2 * M < B
  decoderShift : ∀
    (copy : Fin N)
    (i : Fin (unaryDecoderGates M)),
    M * copy.val < B ∧
    unaryDecoderGates M * copy.val < B ∧
    boolFirstOperand
      ((unaryDecoderCircuit M hM).gate i) +
      M * copy.val < B ∧
    boolFirstOperand
      ((unaryDecoderCircuit M hM).gate i) +
      unaryDecoderGates M * copy.val < B ∧
    boolSecondOperand
      ((unaryDecoderCircuit M hM).gate i) +
      unaryDecoderGates M * copy.val < B
  originalOperands : ∀ i : Fin gates,
    boolFirstOperand (C.circuit.gate i) +
      rawBase N M < B ∧
    boolSecondOperand (C.circuit.gate i) +
      rawBase N M < B
  boundaryCells : ∀ coordinate : Fin N,
    unaryDecoderGates M * coordinate.val < B ∧
    unaryDecoderGates M * coordinate.val +
      unaryDecoderThresholdGates M < B ∧
    exactReference N M 0 coordinate.val < B ∧
    exactReference N M 1 coordinate.val < B ∧
    exactReference N M M coordinate.val < B ∧
    4 * coordinate.val < B ∧
    boundaryReference N M gates
      coordinate.val 0 < B ∧
    boundaryReference N M gates
      coordinate.val 1 < B ∧
    boundaryReference N M gates
      coordinate.val 2 < B ∧
    N * unaryDecoderGates M +
      (C.circuit.output coordinate).val < B

/-- Exact corrected-label descriptors from the physical decoder
banks, source table, and three long zero-filled label columns. -/
theorem setupAndProduceCorrectedLabel_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (h : CorrectedLabelWordBounds C hM B) :
    let Q := unaryDecoderCircuit M hM
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "source.gates" = gates ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "label.gate.count" =
          unaryDecoderGates M ∧
        DecoderBoolGateArrays Q σ ∧
        RawSourceDescriptorArrays C σ ∧
        σ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        (σ.arrs "label.kind").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg0").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg1").length =
          N * unaryDecoderGates M + gates + N * 4)
      setupAndProduceCorrectedLabel
      (fun σ τ =>
        LabelBoolGateArrays P τ ∧
        RawSourceDescriptorArrays C τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (36 +
        ((((58 * unaryDecoderGates M + 10) + 4) *
          N + 6) + 4 +
        ((58 + 4) * gates + 6) + 4 +
        ((41 + ((47 + 4) * 4 + 6) + 4 + 4) *
          N + 6))) := by
  dsimp
  intro σ ⟨hNσ, hMσ, hGσ, hDσ,
    hBaseσ, hLabelCountσ, hDecoderσ,
    hRawσ, hMapσ, hKindLengthσ,
    hArg0Lengthσ, hArg1Lengthσ⟩
  obtain ⟨υ, rScalars, hRawBaseυ,
    hBoundaryBaseυ, _, _,
    hOriginalυ, hParallelυ,
    hInputυ, hBoundaryCoordυ,
    hBoundarySlotυ, hTwiceυ,
    hInputOffsetυ, hGateOffsetυ⟩ :=
    (setupCorrectedLabelScalars_spec
      B N M gates (by have := h.wordNine; omega)
      h.coordinate h.unary h.gateBound
      h.decoder h.rawBaseBound h.boundaryBase
      h.fourN (by simpa [Nat.mul_comm]
        using h.corrected) h.twiceM)
      σ ⟨hNσ, hMσ, hGσ, hDσ⟩
  have hDecoderυ : DecoderBoolGateArrays
      (unaryDecoderCircuit M hM) υ := by
    rcases hDecoderσ with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rScalars.frame_arr "decoder.kind"
        (by decide)]
      exact hk
    · rw [rScalars.frame_arr "decoder.arg0"
        (by decide)]
      exact ha0
    · rw [rScalars.frame_arr "decoder.arg1"
        (by decide)]
      exact ha1
  have hRawυ : RawSourceDescriptorArrays C υ := by
    rcases hRawσ with ⟨hk, ha0, ha1, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rScalars.frame_arr "raw.kind"
        (by decide)]
      exact hk
    · rw [rScalars.frame_arr "raw.arg0"
        (by decide)]
      exact ha0
    · rw [rScalars.frame_arr "raw.arg1"
        (by decide)]
      exact ha1
    · rw [rScalars.frame_arr "raw.output"
        (by decide)]
      exact ho
  have hMapυ : υ.arrs "unary.decoderOutput" =
      decoderOutputWords N M := by
    rw [rScalars.frame_arr
      "unary.decoderOutput" (by decide)]
    exact hMapσ
  have hLengthυ (name : String)
      (hName : name ∉
        setupCorrectedLabelScalars.warrs) :
      (υ.arrs name).length =
        (σ.arrs name).length := by
    rw [rScalars.frame_arr name hName]
  have hLabelCountυ :
      υ.vars "label.gate.count" =
        unaryDecoderGates M := by
    rw [rScalars.frame_var
      "label.gate.count" (by decide)]
    exact hLabelCountσ
  have hDυ : υ.vars "unary.decoderGateCount" =
      unaryDecoderGates M := by
    rw [rScalars.frame_var
      "unary.decoderGateCount" (by decide)]
    exact hDσ
  have hBaseυ : υ.vars "unary.exactBase" =
      unaryDecoderThresholdGates M := by
    rw [rScalars.frame_var
      "unary.exactBase" (by decide)]
    exact hBaseσ
  obtain ⟨τ, rLabel, hLabelτ,
    hRawτ, _, hinτ, houtτ⟩ :=
    (produceCorrectedLabelTable_spec
      C hM h.wordNine h.coordinate
      h.unary h.binaryInputs h.unaryInputs
      h.decoder h.rawBaseBound h.gateBound
      h.corrected h.threshold h.twiceM
      h.decoderShift h.originalOperands
      h.boundaryCells)
      υ ⟨hDecoderυ, hRawυ, hMapυ,
        hParallelυ, hInputυ,
        hLabelCountυ,
        (hLengthυ "label.kind" (by decide)).trans hKindLengthσ,
        (hLengthυ "label.arg0" (by decide)).trans hArg0Lengthσ,
        (hLengthυ "label.arg1" (by decide)).trans hArg1Lengthσ,
        hOriginalυ, hRawBaseυ,
        hInputOffsetυ, hGateOffsetυ,
        hBoundaryCoordυ, hBoundarySlotυ,
        hDυ, hBaseυ, hTwiceυ,
        hBoundaryBaseυ⟩
  refine ⟨τ, ?_, hLabelτ,
    hRawτ, ?_, ?_⟩
  · simpa [setupAndProduceCorrectedLabel]
      using rScalars.seq rLabel
  · exact hinτ.trans
      (rScalars.frame_inp (by decide))
  · exact houtτ.trans
      (rScalars.out_eq (by decide))

/-- Initial long-bank lengths in the exact arithmetic form
required by the corrected-label table certificate. -/
theorem initial_corrected_label_lengths_exact
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (q : ℕ) (bits : List ℕ) :
    ((initEnv
      (StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
        C q) bits).arrs "label.kind").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
    ((initEnv
      (StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
        C q) bits).arrs "label.arg0").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
    ((initEnv
      (StrongSpernerPhysicalArrayCapacities.physicalArrayCapacity
        C q) bits).arrs "label.arg1").length =
        N * unaryDecoderGates M + gates + N * 4 := by
  simpa [correctedLabelGateCount_exact C] using
    StrongSpernerPhysicalArrayCapacities.initial_label_bank_lengths
      C q bits

/-- The complete fixed physical decoder and corrected-label table
writer. The parser may already have filled `raw.*`; only the other
bank lengths are prescribed. -/
def setupDecoderAndCorrectedLabel : Com :=
  .seq setupAndProduceUnaryDecoder
    setupAndProduceCorrectedLabel

/-- Composition from a populated parser source table to the exact
corrected unary-label table. This is an actual fixed RAM command;
all hypotheses are explicit bounded-word margins or exact physical
bank capacities. -/
theorem setupDecoderAndCorrectedLabel_run
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (σ : Env)
    (hB : 7 < B)
    (hK : paperCopyCount N M < B)
    (hDecoderBudget : 6 * (M + 1) ^ 2 < B)
    (hPhysicalDecoderBudget :
      decoderPhysicalWordBudget N M < B)
    (hLabelBounds :
      CorrectedLabelWordBounds C hM B)
    (hNσ : σ.vars "source.N" = N)
    (hMσ : σ.vars "source.M" = M)
    (hGσ : σ.vars "source.gates" = gates)
    (hRawσ : RawSourceDescriptorArrays C σ)
    (hThresholdLengths :
      (σ.arrs "threshold.kind").length =
        unaryDecoderThresholdGates M ∧
      (σ.arrs "threshold.arg0").length =
        unaryDecoderThresholdGates M ∧
      (σ.arrs "threshold.arg1").length =
        unaryDecoderThresholdGates M)
    (hDecoderLengths :
      (σ.arrs "decoder.kind").length =
        unaryDecoderGates M ∧
      (σ.arrs "decoder.arg0").length =
        unaryDecoderGates M ∧
      (σ.arrs "decoder.arg1").length =
        unaryDecoderGates M)
    (hMapLength :
      (σ.arrs "unary.decoderOutput").length =
        N * Nat.size M)
    (hLabelLengths :
      (σ.arrs "label.kind").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
      (σ.arrs "label.arg0").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
      (σ.arrs "label.arg1").length =
        N * unaryDecoderGates M + gates + N * 4) :
    ∃ τ, Run B setupDecoderAndCorrectedLabel σ τ
      (((26 + (12 * Nat.size M + 12 + 36)) +
        physicalDecoderCost N M) +
        (36 +
          ((((58 * unaryDecoderGates M + 10) + 4) *
            N + 6) + 4 +
          ((58 + 4) * gates + 6) + 4 +
          ((41 + ((47 + 4) * 4 + 6) + 4 + 4) *
            N + 6)))) ∧
      LabelBoolGateArrays
        (C.unaryCorrectedLabelCircuit hM) τ ∧
      RawSourceDescriptorArrays C τ ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, rDecoder,
    _, hDecoderυ, hMapυ,
    hNυ, hMυ, hGυ,
    hDecoderCountυ, hExactBaseυ,
    hLabelCountυ, hinDecoder, houtDecoder⟩ :=
    setupAndProduceUnaryDecoder_run
      C hN hM σ hB hK
      hDecoderBudget hPhysicalDecoderBudget
      hNσ hMσ hGσ
      hThresholdLengths hDecoderLengths
      hMapLength
  have hRawυ : RawSourceDescriptorArrays C υ := by
    rcases hRawσ with ⟨hk, ha0, ha1, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rDecoder.frame_arr "raw.kind"
        (by decide)]
      exact hk
    · rw [rDecoder.frame_arr "raw.arg0"
        (by decide)]
      exact ha0
    · rw [rDecoder.frame_arr "raw.arg1"
        (by decide)]
      exact ha1
    · rw [rDecoder.frame_arr "raw.output"
        (by decide)]
      exact ho
  have hLabelLengthsυ :
      (υ.arrs "label.kind").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
      (υ.arrs "label.arg0").length =
        N * unaryDecoderGates M + gates + N * 4 ∧
      (υ.arrs "label.arg1").length =
        N * unaryDecoderGates M + gates + N * 4 := by
    rcases hLabelLengths with ⟨hk, ha0, ha1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [rDecoder.frame_arr "label.kind"
        (by decide)]
      exact hk
    · rw [rDecoder.frame_arr "label.arg0"
        (by decide)]
      exact ha0
    · rw [rDecoder.frame_arr "label.arg1"
        (by decide)]
      exact ha1
  obtain ⟨τ, rLabel, hLabelτ,
    hRawτ, hinLabel, houtLabel⟩ :=
    (setupAndProduceCorrectedLabel_spec
      C hM hLabelBounds)
      υ ⟨hNυ, hMυ, hGυ,
        hDecoderCountυ, hExactBaseυ,
        hLabelCountυ, hDecoderυ,
        hRawυ, hMapυ,
        hLabelLengthsυ.1,
        hLabelLengthsυ.2.1,
        hLabelLengthsυ.2.2⟩
  refine ⟨τ, ?_, hLabelτ,
    hRawτ, ?_, ?_⟩
  · simpa [setupDecoderAndCorrectedLabel]
      using rDecoder.seq rLabel
  · exact hinLabel.trans hinDecoder
  · exact houtLabel.trans houtDecoder

end StrongSpernerDecoderToCorrectedLabelRAM
end FairDivision.FE.Hardness
