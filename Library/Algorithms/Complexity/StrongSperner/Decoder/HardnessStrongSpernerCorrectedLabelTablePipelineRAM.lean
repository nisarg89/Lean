import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedDecoderTableRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedRawAppendTableRAM
import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryTableRAM
import Mathlib.Tactic

/-!
# Complete corrected unary label gate table

This fixed command copies the standalone unary decoder across
coordinates, appends the original Boolean gates through the decoder
output map, and writes the four boundary-correction gates for each
coordinate. The explicit cursor reset is needed because the append
loop leaves `raw.gate.i` at its last stored gate. The proof is source
only and has not been compiled under the user's zero-build request.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedLabelTablePipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedDecoderTableRAM
open StrongSpernerCorrectedRawAppendTableRAM
open StrongSpernerCorrectedBoundaryTableRAM
open StrongSpernerDecoderBoolGateStoreRAM
open StrongSpernerLabelBoolGateLoadRAM
open StrongSpernerLabelBoolGateStoreRAM
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerRawDescriptorFinish
open StrongSpernerDecoderOutputMapNumeric
open StrongSpernerRawGateArraysRAM

private def rawBase (N M : ℕ) : ℕ :=
  N * unaryDecoderGates M

private def resetRawAppendOffsets : Com :=
  .seq (.assign "parallel.inputOffset" (.lit 0))
    (.assign "parallel.gateOffset" (.var "unary.rawBase"))

/-- One data-independent command for all corrected label descriptors. -/
def produceCorrectedLabelTable : Com :=
  .seq copyCorrectedDecoderTable
    (.seq resetRawAppendOffsets
      (.seq emitCorrectedRawAppendTable
        (.seq
          (.assign "raw.gate.i"
            (.add (.var "unary.rawBase")
              (.var "unary.original.count")))
          emitCorrectedBoundaryTable)))

/-- The three physical descriptor loops construct the exact corrected
unary label circuit, including all boundary gates. -/
theorem produceCorrectedLabelTable_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M)
    (hB : 9 < B)
    (hNB : N < B)
    (hMB : M < B)
    (hBinaryInputs : N * Nat.size M < B)
    (hUnaryInputs : N * M < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hNDecoderB : N * unaryDecoderGates M < B)
    (hGatesB : gates < B)
    (hCorrected :
      N * unaryDecoderGates M + gates + N * 4 < B)
    (hThresholdB : unaryDecoderThresholdGates M < B)
    (hTwiceMB : 2 * M < B)
    (hShift : ∀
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
        unaryDecoderGates M * copy.val < B)
    (hOperandBounds : ∀ i : Fin gates,
      boolFirstOperand (C.circuit.gate i) +
        rawBase N M < B ∧
      boolSecondOperand (C.circuit.gate i) +
        rawBase N M < B)
    (hCoordinateBounds : ∀ coordinate : Fin N,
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
        (C.circuit.output coordinate).val < B) :
    let Q := unaryDecoderCircuit M hM
    let P := C.unaryCorrectedLabelCircuit hM
    Spec B
      (fun σ =>
        DecoderBoolGateArrays Q σ ∧
        RawSourceDescriptorArrays C σ ∧
        σ.arrs "unary.decoderOutput" =
          decoderOutputWords N M ∧
        σ.vars "parallel.copy.count" = N ∧
        σ.vars "label.input.count" = M ∧
        σ.vars "label.gate.count" =
          unaryDecoderGates M ∧
        (σ.arrs "label.kind").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg0").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        (σ.arrs "label.arg1").length =
          N * unaryDecoderGates M + gates + N * 4 ∧
        σ.vars "unary.original.count" = gates ∧
        σ.vars "unary.rawBase" = rawBase N M ∧
        σ.vars "parallel.inputOffset" = 0 ∧
        σ.vars "parallel.gateOffset" = rawBase N M ∧
        σ.vars "unary.boundary.coordinate.limit" = N ∧
        σ.vars "unary.boundary.slot.limit" = 4 ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.twiceM" = 2 * M ∧
        σ.vars "unary.boundary.rawGateBase" =
          rawBase N M + gates)
      produceCorrectedLabelTable
      (fun σ τ =>
        LabelBoolGateArrays P τ ∧
        RawSourceDescriptorArrays C τ ∧
        τ.vars "raw.gate.i" =
          rawBase N M + gates + N * 4 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((((58 * unaryDecoderGates M + 10) + 4) *
          N + 6) + 4 +
        ((58 + 4) * gates + 6) + 4 +
        ((41 + ((47 + 4) * 4 + 6) + 4 + 4) *
          N + 6)) := by
  dsimp
  let P := C.unaryCorrectedLabelCircuit hM
  have hRawGateB : rawBase N M + gates < B := by
    dsimp [rawBase]
    omega
  intro σ ⟨hQσ, hRawσ, hMapσ,
    hCopyLimitσ, hInputCountσ,
    hLabelGateCountσ, hKindLenσ,
    hArg0Lenσ, hArg1Lenσ,
    hOriginalCountσ, hRawBaseσ,
    hInputOffsetσ, hGateOffsetσ,
    hBoundaryLimitσ, hSlotLimitσ,
    hDecoderCountσ, hExactBaseσ,
    hTwiceMσ, hBoundaryBaseσ⟩
  obtain ⟨υ, rCopy, _, hPrefixυ,
    _, hinυ, houtυ⟩ :=
    (copyCorrectedDecoderTable_spec
      C hM hB hNB hMB hDecoderB
      hUnaryInputs hNDecoderB hCorrected
      hShift)
      σ ⟨hQσ, hCopyLimitσ,
        hInputCountσ, hLabelGateCountσ,
        hKindLenσ, hArg0Lenσ,
        hArg1Lenσ⟩
  have hRawυ : RawSourceDescriptorArrays C υ := by
    rcases hRawσ with ⟨hk, hu, hv, ho⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rCopy.frame_arr "raw.kind" (by decide)]
      exact hk
    · rw [rCopy.frame_arr "raw.arg0" (by decide)]
      exact hu
    · rw [rCopy.frame_arr "raw.arg1" (by decide)]
      exact hv
    · rw [rCopy.frame_arr "raw.output" (by decide)]
      exact ho
  have hMapυ : υ.arrs "unary.decoderOutput" =
      decoderOutputWords N M := by
    rw [rCopy.frame_arr "unary.decoderOutput"
      (by decide)]
    exact hMapσ
  have hRawBaseυ : υ.vars "unary.rawBase" = rawBase N M := by
    rw [rCopy.frame_var "unary.rawBase" (by decide)]
    exact hRawBaseσ
  let inputReady := υ.setVar "parallel.inputOffset" 0
  have rInput : Run B (.assign "parallel.inputOffset" (.lit 0)) υ inputReady 2 := by
    simpa [inputReady, Expr.size] using Run.assign (evalB_lit (by omega : 0 < B))
  let appendState := inputReady.setVar "parallel.gateOffset" (rawBase N M)
  have hRawBaseReady : inputReady.vars "unary.rawBase" = rawBase N M := by
    simpa [inputReady, Env.setVar] using hRawBaseυ
  have hRawBaseBound : rawBase N M < B := hNDecoderB
  have eBase : (Expr.var "unary.rawBase").evalB B inputReady = some (rawBase N M) := by
    simpa only [hRawBaseReady] using
      (evalB_var (B := B) (σ := inputReady) (x := "unary.rawBase")
        (by simpa only [hRawBaseReady] using hRawBaseBound))
  have rOffset : Run B
      (.assign "parallel.gateOffset" (.var "unary.rawBase")) inputReady appendState 2 := by
    simpa [appendState, Expr.size] using Run.assign eBase
  have rReset : Run B resetRawAppendOffsets υ appendState 4 := rInput.seq rOffset
  have hAppendPre :
      appendState.vars "unary.original.count" = gates ∧
      appendState.vars "unary.rawBase" = rawBase N M ∧
      appendState.vars "parallel.inputOffset" = 0 ∧
      appendState.vars "parallel.gateOffset" = rawBase N M ∧
      RawSourceDescriptorArrays C appendState ∧
      appendState.arrs "unary.decoderOutput" =
        decoderOutputWords N M ∧
      LabelBoolGatePrefixes P (rawBase N M) appendState := by
    have hCountυ : υ.vars "unary.original.count" = gates := by
      rw [rCopy.frame_var "unary.original.count" (by decide)]
      exact hOriginalCountσ
    refine ⟨?_, ?_, by simp [appendState, inputReady, Env.setVar],
      by simp [appendState, Env.setVar], ?_, ?_, ?_⟩
    · simpa [appendState, inputReady, Env.setVar] using hCountυ
    · simpa [appendState, Env.setVar] using hRawBaseReady
    · simpa [appendState, inputReady, RawSourceDescriptorArrays] using hRawυ
    · simpa [appendState, inputReady] using hMapυ
    · simpa [appendState, inputReady, rawBase, LabelBoolGatePrefixes] using hPrefixυ
  obtain ⟨θ, rAppend, hRawθ,
    _, hPrefixθ, _, hinθ,
    houtθ⟩ :=
    (emitCorrectedRawAppendTable_spec
      C hM hB hBinaryInputs
      hUnaryInputs hGatesB hNDecoderB
      hCorrected hOperandBounds)
      appendState hAppendPre
  have hBaseθ : θ.vars "unary.rawBase" =
      rawBase N M := by
    rw [rAppend.frame_var
      "unary.rawBase" (by decide)]
    exact hAppendPre.2.1
  have hCountθ : θ.vars "unary.original.count" =
      gates := by
    rw [rAppend.frame_var
      "unary.original.count" (by decide)]
    exact hAppendPre.1
  have eCursor :
      (Expr.add (.var "unary.rawBase")
        (.var "unary.original.count")).evalB B θ =
        some (rawBase N M + gates) := by
    simpa only [Bop.apply_add, hBaseθ, hCountθ] using
      (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := θ)
          (x := "unary.rawBase")
          (by simpa [hBaseθ, rawBase]
            using hNDecoderB))
        (evalB_var (B := B) (σ := θ)
          (x := "unary.original.count")
          (by simpa [hCountθ]
            using hGatesB))
        (by simpa only [hBaseθ, hCountθ,
          Bop.apply_add, rawBase] using
          hRawGateB))
  let lambdaState := θ.setVar "raw.gate.i"
    (rawBase N M + gates)
  have rCursor : Run B
      (.assign "raw.gate.i"
        (.add (.var "unary.rawBase")
          (.var "unary.original.count")))
      θ lambdaState 4 := by
    simpa [lambdaState, Expr.size] using Run.assign eCursor
  have rBefore : Run B
      (.seq copyCorrectedDecoderTable
        (.seq resetRawAppendOffsets emitCorrectedRawAppendTable)) σ θ
      ((((58 * unaryDecoderGates M + 10) + 4) *
          N + 6) + 4 + ((58 + 4) * gates + 6)) := by
    simpa only [Nat.add_assoc] using rCopy.seq (rReset.seq rAppend)
  have hBoundaryPre :
      lambdaState.vars "unary.boundary.coordinate.limit" = N ∧
      lambdaState.vars "unary.boundary.slot.limit" = 4 ∧
      lambdaState.vars "unary.decoderGateCount" =
        unaryDecoderGates M ∧
      lambdaState.vars "unary.exactBase" =
        unaryDecoderThresholdGates M ∧
      lambdaState.vars "unary.twiceM" = 2 * M ∧
      lambdaState.vars "unary.boundary.rawGateBase" =
        N * unaryDecoderGates M + gates ∧
      lambdaState.vars "unary.rawBase" =
        N * unaryDecoderGates M ∧
      lambdaState.vars "raw.gate.i" =
        N * unaryDecoderGates M + gates ∧
      LabelBoolGatePrefixes P
        (N * unaryDecoderGates M + gates) lambdaState ∧
      RawSourceDescriptorArrays C lambdaState := by
    refine ⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · have hθ : θ.vars "unary.boundary.coordinate.limit" =
          N := by
        rw [rBefore.frame_var "unary.boundary.coordinate.limit"
          (by decide)]
        simpa [rawBase] using hBoundaryLimitσ
      simpa [lambdaState, Env.setVar] using hθ
    · have hθ : θ.vars "unary.boundary.slot.limit" =
          4 := by
        rw [rBefore.frame_var "unary.boundary.slot.limit"
          (by decide)]
        simpa [rawBase] using hSlotLimitσ
      simpa [lambdaState, Env.setVar] using hθ
    · have hθ : θ.vars "unary.decoderGateCount" =
          unaryDecoderGates M := by
        rw [rBefore.frame_var "unary.decoderGateCount"
          (by decide)]
        simpa [rawBase] using hDecoderCountσ
      simpa [lambdaState, Env.setVar] using hθ
    · have hθ : θ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M := by
        rw [rBefore.frame_var "unary.exactBase"
          (by decide)]
        simpa [rawBase] using hExactBaseσ
      simpa [lambdaState, Env.setVar] using hθ
    · have hθ : θ.vars "unary.twiceM" =
          2 * M := by
        rw [rBefore.frame_var "unary.twiceM"
          (by decide)]
        simpa [rawBase] using hTwiceMσ
      simpa [lambdaState, Env.setVar] using hθ
    · have hθ : θ.vars "unary.boundary.rawGateBase" =
          N * unaryDecoderGates M + gates := by
        rw [rBefore.frame_var "unary.boundary.rawGateBase"
          (by decide)]
        simpa [rawBase] using hBoundaryBaseσ
      simpa [lambdaState, Env.setVar] using hθ
    · simpa [lambdaState, Env.setVar, rawBase] using
        hBaseθ
    · simp [lambdaState, Env.setVar, rawBase]
    · change LabelBoolGatePrefixes P (N * unaryDecoderGates M + gates) θ
      exact hPrefixθ
    · simpa [lambdaState, RawSourceDescriptorArrays] using hRawθ
  obtain ⟨τ, rBoundary, hLabelτ,
    hRawτ, hCursorτ, _,
    hinτ, houtτ⟩ :=
    (emitCorrectedBoundaryTable_spec
      C hM hB hNB hGatesB
      hUnaryInputs hDecoderB
      hThresholdB hTwiceMB
      hNDecoderB
      (by simpa [rawBase] using hRawGateB)
      hCorrected hCoordinateBounds)
      lambdaState hBoundaryPre
  refine ⟨τ, ?_, hLabelτ, hRawτ, ?_, ?_, ?_⟩
  · have rFull := rCopy.seq (rReset.seq (rAppend.seq (rCursor.seq rBoundary)))
    simpa only [produceCorrectedLabelTable] using rFull.mono (by omega)
  · simpa [rawBase] using hCursorτ
  · exact hinτ.trans ((rCursor.frame_inp (by decide)).trans
      (hinθ.trans ((rReset.frame_inp (by decide)).trans hinυ)))
  · exact houtτ.trans ((rCursor.out_eq (by decide)).trans
      (houtθ.trans ((rReset.out_eq (by decide)).trans houtυ)))

end StrongSpernerCorrectedLabelTablePipelineRAM
end FairDivision.FE.Hardness
