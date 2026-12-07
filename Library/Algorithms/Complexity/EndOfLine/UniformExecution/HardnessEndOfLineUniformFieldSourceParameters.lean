import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramResources
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformCorrectness
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramCertificate
import Algorithms.Complexity.EndOfLine.Mesh.HardnessEndOfLinePolynomialMeshSide
import ArithmeticPrograms.WordPrograms.UniformPolynomial

/-!
# Complete actual unary parameter source for the EOL field circuit

Every runtime parameter is a fixed polynomial or an actual table reader:
the six-power unary mesh, the closed raw arithmetic width, the input atom
count, the native-node bound, and the common internal table width. No
semantic instruction-cost evaluator occurs in the source algorithm.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFieldSource

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformNatTable
open RationalCircuitProgram RationalWordFraction

abbrev Word := List Bool

def bits (z : Word) : ℕ := UniformInput.bits z
def dimension (z : Word) : ℕ := 3 * bits z + 1
def sideLength (z : Word) : ℕ := PolynomialMesh.sideLength (bits z)
def arithmeticWidth (z : Word) : ℕ :=
  workingWidth ((Budget.field (bits z) 1 + 2) *
    ((sideLength z).size + 2 + literalBudget (bits z) + 3))
def atoms (z : Word) : ℕ := dimension z * (sideLength z).size
def initialNodes (z : Word) : ℕ := atoms z + 1

def program : Word → Word := UniformFormula.sourceProgram

def tableWidth : Word → ℕ :=
  UniformProgramResources.widthSource atoms arithmeticWidth initialNodes id program

def parameterWidth (z : Word) : ℕ := dimension z + sideLength z + arithmeticWidth z + tableWidth z + 10

def parameterValue (u : Word) : ℕ :=
  let z := pairFst u
  match (pairSnd u).length with
  | 0 => dimension z | 1 => sideLength z | 2 => arithmeticWidth z | _ => tableWidth z

def configuration (z : Word) : Word :=
  UniformNatTable.produce parameterWidth (fun _ => 4) parameterValue z

@[polytime] theorem bits_unary : UnaryFn bits := UniformInput.bits_unary
@[polytime] theorem dimension_unary : UnaryFn dimension :=
  ((UnaryFn.const 3).mul bits_unary).add (UnaryFn.const 1)

@[polytime] theorem sideLength_unary : UnaryFn sideLength :=
  (UnaryFn.const 2).add ((UnaryFn.const (10 ^ 33)).mul (dimension_unary.pow_const 6))

@[polytime] theorem arithmeticWidth_unary : UnaryFn arithmeticWidth := by
  have hNodes : UnaryFn (fun z => Budget.field (bits z) 1) :=
    (bits_unary.polynomial coordinateNodePolynomial).of_eq
      (fun z => coordinateNodePolynomial_eval (bits z))
  have hLiterals : UnaryFn (fun z => literalBudget (bits z)) :=
    ((UnaryFn.const 3).mul bits_unary).add (UnaryFn.const 100)
  have hFields := ((sideLength_unary.size.add (UnaryFn.const 2)).add hLiterals).add (UnaryFn.const 3)
  have hRaw := (hNodes.add (UnaryFn.const 2)).mul hFields
  exact ((UnaryFn.const 2).mul hRaw).add (UnaryFn.const 4)

@[polytime] theorem atoms_unary : UnaryFn atoms := dimension_unary.mul sideLength_unary.size
@[polytime] theorem initialNodes_unary : UnaryFn initialNodes := atoms_unary.add (UnaryFn.const 1)
@[polytime] theorem program_mem_FP : program ∈ FP := UniformFormula.sourceProgram_mem_FP
@[polytime] theorem tableWidth_unary : UnaryFn tableWidth :=
  UniformProgramResources.widthSource_unary atoms_unary arithmeticWidth_unary initialNodes_unary
    id_mem_FP program_mem_FP
@[polytime] theorem parameterWidth_unary : UnaryFn parameterWidth :=
  (((dimension_unary.add sideLength_unary).add arithmeticWidth_unary).add
    tableWidth_unary).add (UnaryFn.const 10)
@[polytime] theorem parameterValue_unary : UnaryFn parameterValue := by
  have hCases := UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0))
    dimension_unary.lift
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) sideLength_unary.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2))
        arithmeticWidth_unary.lift tableWidth_unary.lift))
  apply hCases.of_eq
  intro u
  match hi : (pairSnd u).length with
  | 0 => simp [parameterValue, hi]
  | 1 => simp [parameterValue, hi]
  | 2 => simp [parameterValue, hi]
  | n + 3 => simp [parameterValue, hi]
@[polytime] theorem configuration_mem_FP : configuration ∈ FP :=
  UniformNatTable.produce_mem_FP parameterWidth_unary (UnaryFn.const 4) parameterValue_unary

/-- Literal four-field canonical grid initializer input. -/
theorem configuration_eq (z : Word) : configuration z =
    UniformNatTable.encode (parameterWidth z)
      [dimension z, sideLength z, arithmeticWidth z, tableWidth z] := by
  let values := [dimension z, sideLength z, arithmeticWidth z, tableWidth z]
  have hFields : ∀ i < 4, parameterValue (pair z (List.replicate i true)) =
      values.getD i 0 := by
    intro i hi
    interval_cases i <;> simp only [parameterValue, pairFst_pair, pairSnd_pair,
      List.length_replicate, values, List.getD_cons_zero, List.getD_cons_succ]
  exact UniformNatTable.produce_eq_encode parameterWidth (fun _ => 4) parameterValue z values rfl hFields

variable {N gs gp : ℕ}

@[simp] theorem dimension_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    dimension (UniformInput.encode C source) = 3 * N + 1 := by simp [dimension, bits]
@[simp] theorem sideLength_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    sideLength (UniformInput.encode C source) = PolynomialMesh.sideLength N := by simp [sideLength, bits]
@[simp] theorem arithmeticWidth_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    arithmeticWidth (UniformInput.encode C source) = workingWidth (labelRawWidth N (PolynomialMesh.sideLength N)) := by
  simp [arithmeticWidth, labelRawWidth, bits]
@[simp] theorem atoms_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    atoms (UniformInput.encode C source) = (3 * N + 1) * (PolynomialMesh.sideLength N).size := by
  simp [atoms]

/-- The actual source-table ruler equals the one used by the complete
native Program agreement theorem. -/
theorem tableWidth_code (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    tableWidth (UniformInput.encode C source) =
      (UniformProgramResources.parameters C (labelProgram C source) (UniformInput.encode C source)
        (program (UniformInput.encode C source))
        ((3 * N + 1) * (PolynomialMesh.sideLength N).size)
        (workingWidth (labelRawWidth N (PolynomialMesh.sideLength N)))
        ((3 * N + 1) * (PolynomialMesh.sideLength N).size + 1)).width := by
  simpa [tableWidth, initialNodes] using UniformProgramResources.widthSource_eq
    (K := atoms) (U := arithmeticWidth) (initialNodes := initialNodes)
    (source := id) (program := program) (UniformInput.encode C source) C source (labelProgram C source)
    (UniformFormula.sourceProgram_describes C source) rfl

/-- The single global table ruler also pays the atom initialization pass. -/
theorem grid_room (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    dimension (UniformInput.encode C source) + arithmeticWidth (UniformInput.encode C source) +
      3 * atoms (UniformInput.encode C source) + 10 ≤ tableWidth (UniformInput.encode C source) := by
  rw [tableWidth_code]
  let d := UniformProgramResources.parameters C (labelProgram C source) (UniformInput.encode C source)
    (program (UniformInput.encode C source))
    ((3 * N + 1) * (PolynomialMesh.sideLength N).size)
    (workingWidth (labelRawWidth N (PolynomialMesh.sideLength N)))
    ((3 * N + 1) * (PolynomialMesh.sideLength N).size + 1)
  have hBase : 2 ≤ d.base := d.base_two_le
  have hPow : d.base ≤ d.base ^ 8 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < d.base) (show 1 ≤ 8 by omega)
  have hSum : (3 * N + 1) + workingWidth (labelRawWidth N (PolynomialMesh.sideLength N)) +
      (3 * N + 1) * (PolynomialMesh.sideLength N).size ≤ d.base := by
    dsimp [d, UniformProgramResources.parameters, UniformProgramResources.Parameters.base]
    omega
  simp only [dimension_code, arithmeticWidth_code, atoms_code]
  change _ ≤ d.width
  unfold UniformProgramResources.Parameters.width
  nlinarith

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFieldSource
