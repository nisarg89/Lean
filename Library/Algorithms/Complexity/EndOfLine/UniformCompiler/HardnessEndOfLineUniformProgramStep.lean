import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramInitialize
import ArithmeticPrograms.Rational.UniformFractionDispatchCorrectness
import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformPointerCallCorrectness

/-!
# Exact actual rational-program instruction step

The observed instruction first invokes the actual named retained Boolean
circuit, then compiles the same fixed fraction macro as the native builder,
and finally replaces exactly one shared register row. All intermediate
addresses and the final graph cache are retained literally.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder AIGExpression
open RationalAIGMacros RationalCircuitProgram UniformNatTable UniformRationalProgramTable
open UniformCompilerTemplate

variable {K U W N gs gp inputs outputs : ℕ}

private theorem ofFn_update {count : ℕ} (bank : Fin count → FractionRegister U)
    (i : Fin count) (value : FractionRegister U) :
    List.ofFn (Function.update bank i value) = (List.ofFn bank).set i.val value := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    have hj' : j < count := by simpa using hj
    by_cases h : (⟨j, hj'⟩ : Fin count) = i
    · subst i; simp
    · have hv : j ≠ i.val := fun heq => h (Fin.ext heq)
      simp [Function.update_of_ne h, Ne.symm hv]

/-- Native arithmetic result, with the actual callStage already discharged. -/
theorem arithmetic_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment inputs outputs)
    (word : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (cell : Fin p.cells → FractionRegister U)
    (aig : AIG (Fin K)) (k : Fin p.cells)
    (hProgramWidth : width word ≤ W)
    (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input))
    (hCellFit : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j))
    (hArithmeticRoom : K + U + 2 *
      ((RationalAIGInstruction.callStage (p.program.code k) cell aig).2.decls.size +
        primitiveBudget U * 1001 + 10) ≤ W) :
    let call := RationalAIGInstruction.callStage (p.program.code k) cell aig
    UniformRationalInstructionFrame.arithmetic backend
      (arithmeticFrame (stateCode (UniformInput.encode C source) word W input aig k.val cell)
        (pair (UniformAIG.encode W call.2) (List.replicate call.1.val true))) =
      UniformFractionTemplate.runCode W
        ((RationalAIGInstruction.expression (p.program.code k) input cell call.1).compile call.2) := by
  let op := p.program.code k
  let call := RationalAIGInstruction.callStage op cell aig
  let state := stateCode (UniformInput.encode C source) word W input aig k.val cell
  let context := arithmeticFrame state (pair (UniformAIG.encode W call.2) (List.replicate call.1.val true))
  let data := pairSnd (UniformRationalInstructionFrame.prepare context)
  have hp := RationalAIGInstruction.callStage_prefix op cell aig
  have hInput' : ∀ j, ValidFraction call.2 (input j) := fun j => validFraction_frame hp _ (hi j)
  have hCells' : ∀ j, ValidFraction call.2 (cell j) := fun j => validFraction_frame hp _ (hc j)
  have hCall := RationalAIGInstruction.callStage_valid op cell aig hc
  have hCallBound : call.1.val ≤ W :=
    (UniformAIG.fanin_lt_twice_size call.2 call.1 hCall).le.trans (by nlinarith)
  have hGraph : UniformRationalInstructionFrame.graph context = UniformAIG.encode W call.2 := by
    simp [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.graph]
  have hInputBank : UniformRationalInstructionFrame.inputBank context =
      UniformFractionRegisters.encode W (List.ofFn input) := by
    simp [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.inputBank]
  have hCellBank : UniformRationalInstructionFrame.cellBank context =
      UniformFractionRegisters.encode W (List.ofFn cell) := by
    simp [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.cellBank]
  have hProgram : UniformRationalInstructionFrame.program context = word := by
    simp [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.program]
  have hCallValue : UniformRationalInstructionFrame.callReply context = call.1.val := by
    simp [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.callReply,
      UniformRationalInstructionFrame.tail]
  have hRow (i : ℕ) (hi : i < 11) : UniformRationalInstructionFrame.scalar context i =
      (hDescription.recording.code k).scalar i := by
    simpa [context, state, arithmeticFrame_code, UniformRationalInstructionFrame.scalar,
      UniformRationalInstructionFrame.program, UniformRationalInstructionFrame.row,
      UniformRationalInstructionFrame.tail, Record.field, hi] using hDescription.code_eq k i (by omega)
  have hModel := UniformRationalInstructionFrame.prepare_models C (hDescription.recording.code k) op
    (hDescription.recording.matches k) context input cell call.1
    (by simp [hGraph, UniformAIG.encode]) (by simpa [hProgram] using hProgramWidth)
    hInputBank hCellBank hInputFit hCellFit hCallValue hCallBound hRow
  have hPrepare : UniformRationalInstructionFrame.prepare context = pair (UniformAIG.encode W call.2) data := by
    simp [data, UniformRationalInstructionFrame.prepare, hGraph]
  change UniformRationalInstructionFrame.arithmetic backend context = _
  unfold UniformRationalInstructionFrame.arithmetic
  rw [hPrepare]
  exact UniformRationalInstructionData.compile_correct backend hBackend op input cell call.1 data
    hModel call.2 hInput' hCells' hCall hArithmeticRoom

/-- Exact actual instruction step with its local scalar and graph-room
bounds. The global resource ruler discharges these bounds for every row. -/
theorem step_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment inputs outputs)
    (word : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (cell : Fin p.cells → FractionRegister U)
    (aig : AIG (Fin K)) (k : Fin p.cells)
    (hProgramWidth : width word ≤ W)
    (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input))
    (hCellFit : UniformFractionRegisters.Fits W (List.ofFn cell))
    (hi : ∀ j, ValidFraction aig (input j)) (hc : ∀ j, ValidFraction aig (cell j))
    (hCircuit : UniformPointerCall.CallFits W (p.program.code k))
    (hCallRoom : UniformPointerCall.CallRoom K U W aig.decls.size (p.program.code k))
    (hArithmeticRoom : K + U + 2 *
      ((RationalAIGInstruction.callStage (p.program.code k) cell aig).2.decls.size +
        primitiveBudget U * 1001 + 10) ≤ W) :
    let result := RationalAIGInstruction.compile (p.program.code k) input cell aig
    step backend (stateCode (UniformInput.encode C source) word W input aig k.val cell) =
      stateCode (UniformInput.encode C source) word W input result.2 (k.val + 1)
        (Function.update cell k result.1) := by
  let state := stateCode (UniformInput.encode C source) word W input aig k.val cell
  let op := p.program.code k
  let call := RationalAIGInstruction.callStage op cell aig
  let result := RationalAIGInstruction.compile op input cell aig
  have hCall := UniformPointerCall.callStage_code_of_describes backend hBackend C source p word
    (pair (pointers state) (instructionFrame state)) hDescription k aig cell
    (by simp [state, stateCode, UniformPointerCall.source, pointers])
    (by simp [UniformPointerCall.frame, state, instructionFrame_code, UniformRationalInstructionFrame.graph])
    (by simp [UniformPointerCall.frame, state, instructionFrame_code, UniformRationalInstructionFrame.cellBank])
    (by simp [UniformPointerCall.frame, state, instructionFrame_code, UniformRationalInstructionFrame.program])
    (by simp [UniformPointerCall.frame, state, instructionFrame_code, UniformRationalInstructionFrame.row,
      UniformRationalInstructionFrame.tail]) hCircuit hCellFit hc hCallRoom
  have hArithmetic := arithmetic_code backend hBackend C source p word hDescription input cell aig k
    hProgramWidth hInputFit hCellFit hi hc hArithmeticRoom
  have hCallSize := RationalAIGInstruction.callStage_size op cell aig
  have hExpressionSize := (RationalAIGInstruction.expression op input cell call.1).compile_size call.2
  have hSyntax := RationalAIGInstruction.expression_size op input cell call.1
  have hNewSize : 2 * result.2.decls.size ≤ W := by
    change result.2.decls.size ≤ call.2.decls.size + primitiveBudget U * _ at hExpressionSize
    nlinarith
  have hNewValid := RationalAIGInstruction.compile_valid op input cell aig hi hc
  have hOneFit := UniformFractionRegisters.fits_of_valid result.2 [result.1]
    (by nlinarith) (by simp; nlinarith) hNewSize (by
      intro r hr
      rw [List.mem_singleton] at hr
      subst r
      exact hNewValid)
  have hNewRow : ∀ v ∈ UniformFractionRegisters.rowFields result.1, v ≤ W := by
    intro v hv
    exact hOneFit v (by simp [UniformFractionRegisters.fields, hv])
  have hCallWord : UniformPointerCall.compile backend (pair (pointers state) (instructionFrame state)) =
      pair (UniformAIG.encode W call.2) (List.replicate call.1.val true) := hCall
  have hArithmeticWord : UniformRationalInstructionFrame.arithmetic backend
      (arithmeticFrame state (pair (UniformAIG.encode W call.2) (List.replicate call.1.val true))) =
      UniformFractionTemplate.runCode W result := hArithmetic
  change step backend state = stateCode (UniformInput.encode C source) word W input result.2
    (k.val + 1) (Function.update cell k result.1)
  simp only [step, hCallWord, hArithmeticWord]
  simp only [UniformFractionTemplate.runCode, pairFst_pair, UniformAIG.resultGraph, pairSnd_pair]
  have hCellsWord : cells state = UniformFractionRegisters.encode W (List.ofFn cell) := by
    simp [state, stateCode, cells, stateTail]
  have hCursor : cursor state = k.val := by simp [state, stateCode, cursor, stateTail]
  rw [hCellsWord, hCursor]
  let slot : Fin (List.ofFn cell).length := ⟨k.val, by simp⟩
  have hUpdate := UniformFractionRegisters.update_encode W (List.ofFn cell) slot
    result.1 hCellFit hNewRow
  change UniformFractionRegisters.update
    (pair (UniformFractionRegisters.encode W (List.ofFn cell))
      (pair (List.replicate k.val true) (UniformFractionTemplate.registerCode W result.1))) =
    UniformFractionRegisters.encode W ((List.ofFn cell).set k.val result.1) at hUpdate
  rw [hUpdate, ← ofFn_update cell k result.1]
  simp only [state, stateCode, pointers, program, UniformProgramCompiler.inputs,
    pairFst_pair, pairSnd_pair]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler
