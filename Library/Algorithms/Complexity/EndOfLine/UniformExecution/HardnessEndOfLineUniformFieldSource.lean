import Mathlib.Data.List.GetD
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramCircuit
import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformFieldSourceParameters
import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramGlobalBounds
import ArithmeticPrograms.CircuitCompiler.UniformBitblastBackend
import ArithmeticPrograms.Rational.UniformGridInputCorrectness
import ArithmeticPrograms.CircuitCompiler.UniformAIGStrongSpernerWriter

/-!
# Complete actual FP EOL field-circuit source algorithm

The finite source pipeline constructs the exact field Program, installs grid
input atoms, compiles every shared instruction, reads each Boolean fraction's
low numerator fanin, and emits the existing public StrongSperner word codec.
All stages are actual all-word FP functions with concrete native agreement.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFieldSource

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime Std.Sat
open AIGRawBuilder AIGExpression RationalAIGMacros RationalCircuitProgram RationalWordFraction
open UniformNatTable UniformRationalProgramTable
open StrongSpernerUnaryInputCodec

attribute [local irreducible] PolynomialMesh.sideLength

/-- Actual literal original input bank and cached atom graph. -/
def initial (z : Word) : Word := UniformGridInput.«initialize» (configuration z)

def compilerRequest (z : Word) : Word := pair z (pair (program z) (initial z))

def compiled (z : Word) : Word :=
  UniformProgramCompiler.compile UniformBitblast.backend (compilerRequest z)

/-- The circuit's raw Boolean output is the low numerator bit of each
actual compiled label fraction. -/
def outputValue (u : Word) : ℕ :=
  UniformFractionRegisters.field (pairFst (compiled (pairFst u))) (pairSnd u).length 1

def outputVector (z : Word) : Word :=
  UniformVectorTable.produce tableWidth dimension outputValue z

def writerFrame (z : Word) : Word :=
  pair (List.replicate (dimension z) true) (pair (List.replicate (sideLength z) true)
    (pair (outputVector z) (pairSnd (compiled z))))

/-- Literal complete public source word; no circuit-existence choice occurs. -/
def sourceBits (z : Word) : Word := UniformAIGStrongSpernerWriter.emit (writerFrame z)

theorem initial_mem_FP : initial ∈ FP :=
  mem_FP_comp configuration_mem_FP UniformGridInput.initialize_mem_FP
theorem compilerRequest_mem_FP : compilerRequest ∈ FP :=
  mem_FP_pair id_mem_FP (mem_FP_pair program_mem_FP initial_mem_FP)
theorem compiled_mem_FP : compiled ∈ FP :=
  mem_FP_comp compilerRequest_mem_FP (UniformProgramCompiler.compile_mem_FP UniformBitblast.backend)

section
attribute [local irreducible] compiled tableWidth dimension sideLength

theorem outputValue_unary : UnaryFn outputValue := by
  unfold outputValue
  have hBank : (fun u => pairFst (compiled (pairFst u))) ∈ FP :=
    mem_FP_comp (f := compiled ∘ pairFst) (g := pairFst)
      (mem_FP_comp (f := pairFst) (g := compiled) pairFst_mem_FP compiled_mem_FP)
      pairFst_mem_FP
  exact UniformFractionRegisters.field_unary hBank UnaryFn.index (UnaryFn.const 1)

theorem outputVector_mem_FP : outputVector ∈ FP :=
  UniformVectorTable.produce_mem_FP tableWidth_unary dimension_unary outputValue_unary

theorem writerFrame_mem_FP : writerFrame ∈ FP := by
  unfold writerFrame
  have hGraph : (fun z => pairSnd (compiled z)) ∈ FP :=
    mem_FP_comp (f := compiled) (g := pairSnd) compiled_mem_FP pairSnd_mem_FP
  have hDim : (fun z => List.replicate (dimension z) true) ∈ FP := dimension_unary.mem_FP
  have hSide : (fun z => List.replicate (sideLength z) true) ∈ FP := sideLength_unary.mem_FP
  exact mem_FP_pair hDim (mem_FP_pair hSide (mem_FP_pair outputVector_mem_FP hGraph))
end

/-- Actual uniform machine-based polynomial runtime for source generation. -/
theorem source_mem_FP : sourceBits ∈ FP :=
  mem_FP_comp writerFrame_mem_FP UniformAIGStrongSpernerWriter.emit_mem_FP

attribute [local irreducible] UniformInput.encode labelProgram labelRawWidth tableWidth
  RationalAIGProgram.compile UniformProgramCompiler.compile
  UniformFractionRegisters.encode UniformAIG.encode

variable {N gs gp : ℕ}

private theorem workingWidth_positive (w : ℕ) : 0 < workingWidth w := by
  unfold workingWidth
  omega

/-- Literal native initializer with the exact global table ruler. -/
theorem initial_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    initial (UniformInput.encode C source) =
      let D := 3 * N + 1
      let M := PolynomialMesh.sideLength N
      let U := workingWidth (labelRawWidth N M)
      let W := tableWidth (UniformInput.encode C source)
      let native := UniformGridInput.nativeInput D M U
      pair (UniformFractionRegisters.encode W (List.ofFn native.1)) (UniformAIG.encode W native.2) := by
  unfold initial
  rw [configuration_eq, dimension_code, sideLength_code, arithmeticWidth_code]
  apply UniformGridInput.initialize_code
  · unfold UniformGridInput.ParameterFits parameterWidth
    simp only [dimension_code, sideLength_code, arithmeticWidth_code]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simpa [UniformGridInput.Room, atoms] using grid_room C source

private theorem compiled_with_grid_input {D outputs : ℕ}
    (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (p : Fragment D outputs)
    (M raw : ℕ)
    (hDescription : Describes C p (program (UniformInput.encode C source)))
    (hInitial :
      let z := UniformInput.encode C source
      let bank := UniformGridInput.nativeInput D M (workingWidth raw)
      initial z = pair (UniformFractionRegisters.encode (tableWidth z) (List.ofFn bank.1))
        (UniformAIG.encode (tableWidth z) bank.2))
    (hWidth :
      let z := UniformInput.encode C source
      tableWidth z = (UniformProgramResources.parameters C p z (program z)
        (D * M.size) (workingWidth raw) (D * M.size + 1)).width) :
    let z := UniformInput.encode C source
    let result := RationalAIGGridCircuit.built p.program M raw
    compiled z = pair (UniformFractionRegisters.encode (tableWidth z) (List.ofFn result.1))
      (UniformAIG.encode (tableWidth z) result.2) := by
  let z := UniformInput.encode C source
  let bank := UniformGridInput.nativeInput D M (workingWidth raw)
  let result := RationalAIGProgram.compile p.program bank.1 bank.2
  have hi : ∀ j, ValidFraction bank.2 (bank.1 j) := UniformGridInput.nativeInput_valid
  have hNodes : bank.2.decls.size ≤ D * M.size + 1 := UniformGridInput.native_input_nodes D M
  change UniformProgramCompiler.compile UniformBitblast.backend (compilerRequest z) =
    pair (UniformFractionRegisters.encode (tableWidth z) (List.ofFn result.1))
      (UniformAIG.encode (tableWidth z) result.2)
  unfold compilerRequest
  rw [hInitial, hWidth]
  exact UniformProgramResources.compile_correct UniformBitblast.backend UniformBitblast.backend_correct
    C source p (program z) hDescription bank.1 bank.2 (D * M.size + 1) hNodes hi

/-- Exact complete native program output and actual graph/cache. -/
theorem compiled_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    compiled (UniformInput.encode C source) =
      let M := PolynomialMesh.sideLength N
      let W := tableWidth (UniformInput.encode C source)
      let native := RationalAIGGridCircuit.built (labelProgram C source).program M (labelRawWidth N M)
      pair (UniformFractionRegisters.encode W (List.ofFn native.1)) (UniformAIG.encode W native.2) :=
  compiled_with_grid_input C source (labelProgram C source) (PolynomialMesh.sideLength N)
    (labelRawWidth N (PolynomialMesh.sideLength N)) (UniformFormula.sourceProgram_describes C source)
    (initial_code C source) (tableWidth_code C source)

private theorem grid_registers_valid {D outputs cells : ℕ} (p : Program D outputs cells) (M raw : ℕ) :
    let native := RationalAIGGridCircuit.built p M raw
    ∀ j, ValidFraction native.2 (native.1 j) := by
  let bank := UniformGridInput.nativeInput D M (workingWidth raw)
  have hi : ∀ j, ValidFraction bank.2 (bank.1 j) := UniformGridInput.nativeInput_valid
  have hv := RationalAIGProgram.prefix_valid p bank.1 bank.2 hi cells
  let compiled := RationalAIGProgram.compile p bank.1 bank.2
  change ∀ j, ValidFraction compiled.2 (compiled.1 j)
  unfold compiled
  rw [RationalAIGProgram.compile_eq]
  exact fun j => hv (p.output j)

/-- Every final native register is a valid actual AIG address, independently
of its rational interpretation. -/
theorem compiled_registers_valid (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    let M := PolynomialMesh.sideLength N
    let native := RationalAIGGridCircuit.built (labelProgram C source).program M (labelRawWidth N M)
    ∀ j, ValidFraction native.2 (native.1 j) :=
  grid_registers_valid (labelProgram C source).program (PolynomialMesh.sideLength N)
    (labelRawWidth N (PolynomialMesh.sideLength N))

private theorem grid_fits {D : ℕ} (C : EOLCircuitPair N gs gp) (p : Fragment D D)
    (z word : Word) (hDescription : Describes C p word) (M raw : ℕ) :
    let W := (UniformProgramResources.parameters C p z word (D * M.size)
      (workingWidth raw) (D * M.size + 1)).width
    let native := RationalAIGGridCircuit.built p.program M raw
    UniformAIG.Fits W native.2 ∧ UniformFractionRegisters.Fits W (List.ofFn native.1) ∧ D ≤ W := by
  let U := workingWidth raw
  let bank := UniformGridInput.nativeInput D M U
  let native := RationalAIGGridCircuit.built p.program M raw
  let d := UniformProgramResources.parameters C p z word (D * M.size) U (D * M.size + 1)
  have hNodes : bank.2.decls.size ≤ D * M.size + 1 := UniformGridInput.native_input_nodes D M
  have hNodeBound := UniformProgramResources.prefix_nodeBound C p z word
    hDescription bank.1 bank.2 (D * M.size + 1) hNodes p.cells le_rfl
  have hGraph : 2 * (native.2.decls.size + 1) ≤ d.width := by
    change 2 * ((RationalAIGProgram.compile p.program bank.1 bank.2).2.decls.size + 1) ≤ d.width
    rw [RationalAIGProgram.compile_eq]
    exact d.graph_room _ hNodeBound
  have hBase := d.base_le_width
  have hK : D * M.size ≤ d.width := d.scalar_bounds.1.trans hBase
  have hU : U ≤ d.width := (Nat.le_succ _).trans (d.scalar_bounds.2.1.trans hBase)
  have hD : D ≤ d.width := by
    obtain ⟨_, _, _, _, _, _, _, hInputs, _, _, _, _⟩ := d.scalar_bounds
    exact hInputs.trans hBase
  change UniformAIG.Fits d.width native.2 ∧
    UniformFractionRegisters.Fits d.width (List.ofFn native.1) ∧ D ≤ d.width
  refine ⟨UniformAIG.fits_of_size native.2 hK hGraph, ?_, hD⟩
  have hCount : (List.ofFn native.1).length ≤ d.width := by
    simpa only [List.length_ofFn] using hD
  have hSize : 2 * native.2.decls.size ≤ d.width :=
    (Nat.mul_le_mul_left 2 (Nat.le_succ native.2.decls.size)).trans hGraph
  apply UniformFractionRegisters.fits_of_valid native.2 _ hU hCount hSize
  intro r hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  exact grid_registers_valid p.program M raw j

/-- The explicit global width bounds every final graph table and literal
output register; no remaining internal fit premise is needed. -/
theorem compiled_fits (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    let M := PolynomialMesh.sideLength N
    let W := tableWidth (UniformInput.encode C source)
    let native := RationalAIGGridCircuit.built (labelProgram C source).program M (labelRawWidth N M)
    UniformAIG.Fits W native.2 ∧
      UniformFractionRegisters.Fits W (List.ofFn native.1) ∧
      3 * N + 1 ≤ W := by
  rw [tableWidth_code]
  exact grid_fits C (labelProgram C source) (UniformInput.encode C source)
    (program (UniformInput.encode C source)) (UniformFormula.sourceProgram_describes C source)
    (PolynomialMesh.sideLength N) (labelRawWidth N (PolynomialMesh.sideLength N))

/-- Exact low-bit fanin vector extracted from the actual compiled fraction
bank, in the public output coordinate order. -/
theorem outputVector_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    outputVector (UniformInput.encode C source) =
      let M := PolynomialMesh.sideLength N
      let W := tableWidth (UniformInput.encode C source)
      let native := RationalAIGGridCircuit.built (labelProgram C source).program M (labelRawWidth N M)
      UniformVectorTable.encode W (List.ofFn (fun j =>
        ((native.1 j).numerator ⟨0, workingWidth_positive _⟩).val)) := by
  rw [outputVector, UniformVectorTable.produce_eq]
  simp only [dimension_code]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < 3 * N + 1 := by simpa using hi
    have hFit := (compiled_fits C source).2.1
    have hRead := UniformFractionRegisters.field_encode _ _ hFit i 1
      (by simpa using hi') (by unfold workingWidth; omega)
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simp only [outputValue, pairFst_pair, pairSnd_pair, List.length_replicate,
      compiled_code]
    rw [hRead]
    simp only [List.getElem_ofFn, UniformFractionRegisters.rowFields, List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by simp [workingWidth_positive])]
    exact UniformVectorTable.addresses_getD _ ⟨0, workingWidth_positive _⟩

/-- Final byte-for-byte canonical source agreement with the actual native
fieldCircuit. There is no source realization or runtime premise. -/
theorem source_on_internal (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    sourceBits (UniformInput.encode C source) =
      strongSpernerCircuitBits (fieldCircuit C source (PolynomialMesh.sideLength N)) := by
  let M := PolynomialMesh.sideLength N
  let W := tableWidth (UniformInput.encode C source)
  let native := RationalAIGGridCircuit.built (labelProgram C source).program M (labelRawWidth N M)
  let out := RationalAIGGridCircuit.outputRef (labelProgram C source).program M (labelRawWidth N M)
  let bit : Fin (workingWidth (labelRawWidth N M)) := ⟨0, workingWidth_positive _⟩
  have hValid := compiled_registers_valid C source
  have hFit := compiled_fits C source
  have hOut (j : Fin (3 * N + 1)) :
      2 * (out j).gate + (out j).invert.toNat =
        ((native.1 j).numerator bit).val := by
    change 2 * (readRef native.2 ((native.1 j).numerator bit)).gate +
      (readRef native.2 ((native.1 j).numerator bit)).invert.toNat = ((native.1 j).numerator bit).val
    rw [readRef, dif_pos ((hValid j).2.1 bit)]
    exact (UniformAIG.fanin_value _).symm
  have hRefs (j : Fin (3 * N + 1)) : 2 * (out j).gate + (out j).invert.toNat ≤ W := by
    rw [hOut]
    apply hFit.2.1
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨native.1 j, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
    apply List.mem_cons_of_mem
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨bit, rfl⟩)
  have hFrame : writerFrame (UniformInput.encode C source) =
      UniformAIGStrongSpernerWriter.frame (3 * N + 1) M W native.2 out := by
    have hVector : (fun j : Fin (3 * N + 1) => ((native.1 j).numerator bit).val) =
        (fun j => 2 * (out j).gate + (out j).invert.toNat) := funext (fun j => (hOut j).symm)
    unfold writerFrame UniformAIGStrongSpernerWriter.frame
    rw [dimension_code, sideLength_code, outputVector_code, compiled_code, pairSnd_pair]
    change pair (List.replicate (3 * N + 1) true) (pair (List.replicate M true)
      (pair (UniformVectorTable.encode W (List.ofFn (fun j => ((native.1 j).numerator bit).val)))
        (UniformAIG.encode W native.2))) = _
    rw [hVector]
  unfold sourceBits
  rw [hFrame, UniformAIGStrongSpernerWriter.emit_frame native.2 out hFit.1 hFit.2.2 hRefs]
  rfl

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFieldSource
