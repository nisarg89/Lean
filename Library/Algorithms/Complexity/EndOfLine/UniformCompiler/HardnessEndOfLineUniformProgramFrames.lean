import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramCompiler
import ArithmeticPrograms.CircuitCompiler.NativeCompilerRegisterValidity
import ArithmeticPrograms.WordPrograms.UniformInstructionMetadata
import ArithmeticPrograms.Rational.UniformRationalProgramObservation

/-! Literal canonical states and register invariants of the uniform program
source. Every field names an actual native AIG address. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder AIGExpression
open RationalAIGMacros RationalCircuitProgram UniformNatTable UniformRationalProgramTable

variable {K U W N gs gp inputs outputs : ℕ}

def stateCode (source program : Word) (W : ℕ) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig : AIG (Fin K)) (k : ℕ) (cell : Fin cellCount → FractionRegister U) : Word :=
  pair source (pair program (pair (UniformFractionRegisters.encode W (List.ofFn input))
    (pair (UniformAIG.encode W aig) (pair (List.replicate k true)
      (UniformFractionRegisters.encode W (List.ofFn cell))))))

def requestCode (source program : Word) (W : ℕ) (input : Fin inputs → FractionRegister U)
    (aig : AIG (Fin K)) : Word :=
  pair source (pair program (pair (UniformFractionRegisters.encode W (List.ofFn input))
    (UniformAIG.encode W aig)))

@[simp] theorem stateCode_cursor (source program : Word) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig : AIG (Fin K)) (k : ℕ) (cell : Fin cellCount → FractionRegister U) :
    cursor (stateCode source program W input aig k cell) = k := by
  simp [stateCode, cursor, stateTail]

/-- The gathered frame retains the exact native argument banks and cursor. -/
theorem instructionFrame_code (source program : Word) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig : AIG (Fin K)) (k : ℕ) (cell : Fin cellCount → FractionRegister U) :
    instructionFrame (stateCode source program W input aig k cell) =
      pair (UniformAIG.encode W aig) (pair program
        (pair (UniformFractionRegisters.encode W (List.ofFn input))
          (pair (UniformFractionRegisters.encode W (List.ofFn cell))
            (pair (List.replicate k true) [])))) := by
  simp [instructionFrame, stateCode, graph, UniformProgramCompiler.program, UniformProgramCompiler.inputs,
    UniformProgramCompiler.cells, cursor, stateTail]

theorem arithmeticFrame_code (source program : Word) (input : Fin inputs → FractionRegister U)
    {cellCount : ℕ} (aig callAig : AIG (Fin K)) (k : ℕ)
    (cell : Fin cellCount → FractionRegister U) (call : Wire) :
    arithmeticFrame (stateCode source program W input aig k cell)
      (pair (UniformAIG.encode W callAig) (List.replicate call.val true)) =
      pair (UniformAIG.encode W callAig) (pair program
        (pair (UniformFractionRegisters.encode W (List.ofFn input))
          (pair (UniformFractionRegisters.encode W (List.ofFn cell))
            (pair (List.replicate k true) (List.replicate call.val true))))) := by
  simp [arithmeticFrame, stateCode, UniformProgramCompiler.program, UniformProgramCompiler.inputs,
    UniformProgramCompiler.cells, cursor, stateTail]

/-- Described table rows expose exactly their eleven scalar fields. -/
theorem scalar_code (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (word source : Word) (h : Describes C p word) (input : Fin inputs → FractionRegister U)
    (aig : AIG (Fin K)) (cell : Fin p.cells → FractionRegister U) (k : Fin p.cells)
    (call : Wire) (i : ℕ) (hi : i < 11) :
    UniformRationalInstructionFrame.scalar
      (arithmeticFrame (stateCode source word W input aig k.val cell)
        (pair (UniformAIG.encode W aig) (List.replicate call.val true))) i =
      (h.recording.code k).scalar i := by
  rw [arithmeticFrame_code]
  simpa [UniformRationalInstructionFrame.scalar, UniformRationalInstructionFrame.program,
    UniformRationalInstructionFrame.row, UniformRationalInstructionFrame.tail,
    Record.field, hi] using h.code_eq k i (by omega)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler
