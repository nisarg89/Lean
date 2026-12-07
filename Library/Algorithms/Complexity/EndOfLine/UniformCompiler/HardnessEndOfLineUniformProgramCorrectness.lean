import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramStep

/-!
# Exact full source/native rational-program compiler agreement

The proof follows the manuscript-independent circuit implementation's actual
instruction order. Its internal Bounds record collects ordinary finite
width inequalities; the closed global ruler supplies that record. Protected
clipping is removed by an explicit bound on every literal native state.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder AIGExpression
open RationalAIGMacros RationalCircuitProgram UniformNatTable UniformRationalProgramTable
open UniformCompilerTemplate

variable {K U W N gs gp inputs outputs : ℕ}

/-- Internal construction bounds; no field evaluation, correctness, or
polynomial-time implementation premise is included. -/
structure Bounds (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs) (word : Word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K)) (W : ℕ) : Prop where
  programWidth : width word ≤ W
  bitWidth : U ≤ W
  cells : p.cells ≤ W
  inputFit : UniformFractionRegisters.Fits W (List.ofFn input)
  cellFit : ∀ k ≤ p.cells, UniformFractionRegisters.Fits W
    (List.ofFn (RationalAIGProgram.«prefix» p.program input k aig).1)
  graphSize : ∀ k ≤ p.cells, (RationalAIGProgram.«prefix» p.program input k aig).2.decls.size ≤ W
  callFits : ∀ k : Fin p.cells, UniformPointerCall.CallFits W (p.program.code k)
  callRoom : ∀ k : Fin p.cells, UniformPointerCall.CallRoom K U W
    (RationalAIGProgram.«prefix» p.program input k.val aig).2.decls.size (p.program.code k)
  arithmeticRoom : ∀ k : Fin p.cells,
    let old := RationalAIGProgram.«prefix» p.program input k.val aig
    let call := RationalAIGInstruction.callStage (p.program.code k) old.1 old.2
    K + U + 2 * (call.2.decls.size + primitiveBudget U * 1001 + 10) ≤ W

/-- Every literal iterate is the actual native prefix and actual cursor. -/
theorem iterate_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment inputs outputs)
    (word : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hBounds : Bounds C p word input aig W)
    (k : ℕ) (hk : k ≤ p.cells) :
    (step backend)^[k] («initialize» (requestCode (UniformInput.encode C source) word W input aig)) =
      let r := RationalAIGProgram.«prefix» p.program input k aig
      stateCode (UniformInput.encode C source) word W input r.2 k r.1 := by
  induction k with
  | zero => exact initialize_code C p word _ hDescription input aig hBounds.inputFit
  | succ k ih =>
      have hk' : k < p.cells := by omega
      let old := RationalAIGProgram.«prefix» p.program input k aig
      have hp := RationalAIGProgram.prefix_prefix p.program input k aig
      rw [Function.iterate_succ_apply', ih (by omega)]
      rw [step_code backend hBackend C source p word hDescription input old.1 old.2 ⟨k, hk'⟩
        hBounds.programWidth hBounds.inputFit (hBounds.cellFit k (by omega))
        (fun j => validFraction_frame hp _ (hi j))
        (RationalAIGProgram.prefix_valid p.program input aig hi k)
        (hBounds.callFits ⟨k, hk'⟩) (hBounds.callRoom ⟨k, hk'⟩)
        (hBounds.arithmeticRoom ⟨k, hk'⟩)]
      rw [RationalAIGProgram.prefix_succ_eq p.program input k hk' aig]

/-- Exact size of the finite persistent state, including retained source and
Program words. It is polynomial in W and the literal initial request. -/
theorem stateCode_length (source program : Word) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig : AIG (Fin K)) (k : ℕ) (cell : Fin cellCount → FractionRegister U) :
    (stateCode source program W input aig k cell).length =
      2 * source.length + 2 * program.length +
      2 * (UniformFractionRegisters.encode W (List.ofFn input)).length +
      2 * (UniformAIG.encode W aig).length + 2 * k +
      (UniformFractionRegisters.encode W (List.ofFn cell)).length + 10 := by
  simp [stateCode, pair_length]
  ring

set_option maxHeartbeats 1600000 in
theorem canonical_state_cap (source program : Word) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig newAig : AIG (Fin K)) (k : ℕ) (cell : Fin cellCount → FractionRegister U)
    (hU : U ≤ W) (hCells : cellCount ≤ W) (hNodes : newAig.decls.size ≤ W) (hk : k ≤ cellCount) :
    (stateCode source program W input newAig k cell).length ≤
      cap (requestCode source program W input aig) := by
  let z := requestCode source program W input aig
  let T := z.length + 1
  have hRetained : 2 * source.length + 2 * program.length +
      2 * (UniformFractionRegisters.encode W (List.ofFn input)).length ≤ z.length := by
    simp [z, requestCode, pair_length]
    omega
  have hW : W ≤ z.length := by
    simp [z, requestCode, pair_length, UniformAIG.encoded_length]
    omega
  have hT : 0 < T := by omega
  have h2 : T ^ 2 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by omega)
  have h3 : T ^ 3 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by omega)
  have h1 : T ≤ T ^ 8 := by simpa using Nat.pow_le_pow_right hT (show 1 ≤ 8 by omega)
  have hGraph : (UniformAIG.encode W newAig).length ≤ 2 * W + 2 + W * (1 + 4 * W) := by
    rw [UniformAIG.encoded_length]
    nlinarith
  have hBank : (UniformFractionRegisters.encode W (List.ofFn cell)).length ≤
      2 * W + 2 + W * (2 + (1 + 2 * W) * W) := by
    rw [UniformFractionRegisters.encoded_length]
    simp only [List.length_ofFn]
    have hStride : (1 + 2 * U) * cellCount ≤ (1 + 2 * W) * W := Nat.mul_le_mul (by omega) hCells
    nlinarith
  rw [stateCode_length]
  unfold cap
  change _ ≤ 10000000 * T ^ 8
  have hWT : W ≤ T := by omega
  have hkW : k ≤ W := hk.trans hCells
  have hRetained' : 2 * source.length + 2 * program.length +
      2 * (UniformFractionRegisters.encode W (List.ofFn input)).length ≤ T := by omega
  have hW2 : W ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hWT 2
  have hW3 : W ^ 3 ≤ T ^ 3 := Nat.pow_le_pow_left hWT 3
  have hOne : 1 ≤ T ^ 8 := hT.trans_le h1
  calc
    _ ≤ 16 + 13 * T + 9 * T ^ 2 + 2 * T ^ 3 := by
      nlinarith only [hGraph, hBank, hWT, hkW, hRetained', hW2, hW3]
    _ ≤ 10000000 * T ^ 8 := by omega

/-- The concrete protected loop returns exactly the complete native prefix. -/
theorem run_code (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment inputs outputs)
    (word : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hBounds : Bounds C p word input aig W) :
    run backend (requestCode (UniformInput.encode C source) word W input aig) =
      let r := RationalAIGProgram.«prefix» p.program input p.cells aig
      stateCode (UniformInput.encode C source) word W input r.2 p.cells r.1 := by
  have hCount : count (requestCode (UniformInput.encode C source) word W input aig) = p.cells := by
    simpa [count, program, requestCode] using hDescription.cells_eq
  unfold run
  rw [UniformBoundedLoop.run_exact]
  · rw [hCount]
    exact iterate_code backend hBackend C source p word hDescription input aig hi hBounds p.cells le_rfl
  · intro j hj
    rw [hCount] at hj
    rw [iterate_code backend hBackend C source p word hDescription input aig hi hBounds j hj]
    exact canonical_state_cap _ word input aig _ j _ hBounds.bitWidth hBounds.cells
      (hBounds.graphSize j hj) hj

/-- Final output collection follows actual described output cell references. -/
theorem finish_code (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (word source : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (cell : Fin p.cells → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ)
    (hInputFit : UniformFractionRegisters.Fits W (List.ofFn input))
    (hCellFit : UniformFractionRegisters.Fits W (List.ofFn cell)) :
    finish (stateCode source word W input aig k cell) =
      pair (UniformFractionRegisters.encode W (List.ofFn (fun j => cell (p.program.output j))))
        (UniformAIG.encode W aig) := by
  have hUW : U ≤ W := hInputFit _ (by simp [UniformFractionRegisters.fields])
  have hURead : UniformFractionRegisters.bitWidth
      (UniformProgramCompiler.inputs (stateCode source word W input aig k cell)) = U := by
    simp [UniformProgramCompiler.inputs, stateCode, UniformFractionRegisters.bitWidth, UniformFractionRegisters.encode,
      UniformFractionRegisters.fields, UniformNatTable.slot_encode, min_eq_left hUW]
  have hO : UniformRationalProgramTable.outputs (program (stateCode source word W input aig k cell)) = outputs := by
    simpa [program, stateCode] using hDescription.outputs_eq
  have hWidth : width (graph (stateCode source word W input aig k cell)) = W := by
    simp [graph, stateCode, UniformAIG.encode]
  unfold finish
  rw [show graph (stateCode source word W input aig k cell) = UniformAIG.encode W aig by
    simp [graph, stateCode]]
  congr 1
  unfold UniformFractionRegisters.encode
  refine (UniformNatTable.produce_eq_encode _ _ _ _
    (UniformFractionRegisters.fields (List.ofFn (fun j => cell (p.program.output j)))) ?_ ?_).trans ?_
  · simp [UniformFractionRegisters.fields_length, hURead, hO]
  · intro i hi
    simp only [outputField, pairFst_pair, pairSnd_pair, List.length_replicate, hURead, hO]
    by_cases h0 : i = 0
    · subst i; simp [UniformFractionRegisters.fields]
    by_cases h1 : i = 1
    · subst i; simp [UniformFractionRegisters.fields]
    let row := (i - 2) / (1 + 2 * U)
    let column := (i - 2) % (1 + 2 * U)
    have hr : row < outputs := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      change i < 2 + (1 + 2 * UniformFractionRegisters.bitWidth
        (UniformProgramCompiler.inputs (stateCode source word W input aig k cell))) *
        UniformRationalProgramTable.outputs (program (stateCode source word W input aig k cell)) at hi
      rw [hURead, hO] at hi
      rw [Nat.mul_comm]
      omega
    have hc : column < 1 + 2 * U := Nat.mod_lt _ (by omega)
    have hDivision := Nat.mod_add_div (i - 2) (1 + 2 * U)
    have hIndex : i - 2 = (1 + 2 * U) * row + column := by dsimp [row, column]; omega
    have hOutput := hDescription.output_eq ⟨row, hr⟩
    have hRead := UniformFractionRegisters.field_encode W (List.ofFn cell) hCellFit
      (p.program.output ⟨row, hr⟩).val column (by simpa using (p.program.output ⟨row, hr⟩).isLt) hc
    have hFlat := UniformFractionRegisters.flatMap_row_getD
      (List.ofFn (fun j => cell (p.program.output j))) row column (by simpa using hr) hc
    simp only [h0, h1, ite_false]
    change UniformFractionRegisters.field (cells (stateCode source word W input aig k cell))
      (UniformRationalProgramTable.outputRef (program (stateCode source word W input aig k cell)) row)
      column = _
    have hOutputRef : UniformRationalProgramTable.outputRef
        (program (stateCode source word W input aig k cell)) row = (p.program.output ⟨row, hr⟩).val := by
      simpa [program, stateCode] using hOutput
    rw [hOutputRef]
    simp only [cells, stateTail, stateCode, pairSnd_pair]
    unfold UniformFractionRegisters.fields
    rw [List.getD_append_right _ _ 0 _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil]
    rw [hIndex, hRead, hFlat] <;> simp
  · rw [hWidth]

/-- Complete native construction agreement. The closed resource ruler
supplies Bounds, and the concrete Std backend supplies backend.Correct. -/
theorem compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment inputs outputs)
    (word : Word) (hDescription : Describes C p word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (hi : ∀ j, ValidFraction aig (input j)) (hBounds : Bounds C p word input aig W) :
    compile backend (requestCode (UniformInput.encode C source) word W input aig) =
      let r := RationalAIGProgram.compile p.program input aig
      pair (UniformFractionRegisters.encode W (List.ofFn r.1)) (UniformAIG.encode W r.2) := by
  unfold compile
  rw [run_code backend hBackend C source p word hDescription input aig hi hBounds]
  rw [RationalAIGProgram.compile_eq]
  exact finish_code C p word _ hDescription input _ _ p.cells hBounds.inputFit (hBounds.cellFit p.cells le_rfl)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler
