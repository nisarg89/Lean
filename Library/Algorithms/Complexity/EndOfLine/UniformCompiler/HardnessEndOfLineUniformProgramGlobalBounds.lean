import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramResources
import Algorithms.Complexity.EndOfLine.UniformCompiler.HardnessEndOfLineUniformProgramCorrectness
import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformPointerCallResources
import ArithmeticPrograms.CircuitCompiler.RationalAIGProgramValidity

/-!
# The explicit global ruler supplies the complete native-loop Bounds

The only external construction hypotheses are validity of the literal
initial coordinate registers and an ordinary upper bound on the supplied
initial graph's node count. All pointer/cell/input table fits, all native
prefix graph sizes, and both call and post-call arithmetic room follow from
the one explicit polynomial ruler.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramResources

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder AIGExpression
open RationalAIGMacros RationalCircuitProgram UniformRationalProgramTable
open UniformCompilerTemplate

variable {N gs gp K U inputs outputs : ℕ}

/-- Complete literal construction bounds for the actual uniform Program
compiler. There is no per-row resource, circuit or semantic-cost premise. -/
def globalBounds (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (word : Word) (description : Describes C p word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (initialNodes : ℕ) (hInitial : aig.decls.size ≤ initialNodes)
    (hi : ∀ j, ValidFraction aig (input j)) :
    UniformProgramCompiler.Bounds C p word input aig
      (parameters C p (UniformInput.encode C sourceBits) word K U initialNodes).width := by
  let d := parameters C p (UniformInput.encode C sourceBits) word K U initialNodes
  have hFields : K ≤ d.width ∧ U ≤ d.width ∧ inputs ≤ d.width ∧ outputs ≤ d.width ∧
      p.cells ≤ d.width ∧ N ≤ d.width ∧ gs ≤ d.width ∧ gp ≤ d.width ∧ word.length ≤ d.width := by
    have hBase := d.base_le_width
    rcases d.scalar_bounds with
      ⟨hK, hU, _, _, hCells, hWord, _, hInputs, hOutputs, hN, hSucc, hPred⟩
    exact ⟨hK.trans hBase, (Nat.le_succ _).trans (hU.trans hBase), hInputs.trans hBase,
      hOutputs.trans hBase, (Nat.le_succ _).trans (hCells.trans hBase), hN.trans hBase,
      hSucc.trans hBase, hPred.trans hBase, hWord.trans hBase⟩
  have hNative (k : ℕ) (hk : k ≤ p.cells) :
      (RationalAIGProgram.«prefix» p.program input k aig).2.decls.size ≤ d.nodeBound :=
    prefix_nodeBound C p _ word description input aig initialNodes hInitial k hk
  have hGraph2 (k : ℕ) (hk : k ≤ p.cells) :
      2 * (RationalAIGProgram.«prefix» p.program input k aig).2.decls.size ≤ d.width := by
    have h := d.graph_room _ (hNative k hk)
    omega
  have hInitialNode : aig.decls.size ≤ d.nodeBound := by
    change _ ≤ initialNodes + 1024 * primitiveBudget U *
      (costBound p.cells gs gp + 1) * (p.cells + 1)
    omega
  have hInitial2 : 2 * aig.decls.size ≤ d.width := by
    have h := d.graph_room _ hInitialNode
    omega
  have hCost : p.program.operationCost ≤ d.cost :=
    operationCost_bound C p word description
  refine
    { programWidth := (tableWidth_le_length word).trans hFields.2.2.2.2.2.2.2.2
      bitWidth := hFields.2.1
      cells := hFields.2.2.2.2.1
      inputFit := ?_
      cellFit := ?_
      graphSize := ?_
      callFits := ?_
      callRoom := ?_
      arithmeticRoom := ?_ }
  · exact UniformFractionRegisters.fits_of_valid aig _ hFields.2.1
      (by simpa using hFields.2.2.1) hInitial2 (by
        intro r hr
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        exact hi j)
  · intro k hk
    let old := RationalAIGProgram.«prefix» p.program input k aig
    apply UniformFractionRegisters.fits_of_valid old.2 _ hFields.2.1
      (by simpa using hFields.2.2.2.2.1) (hGraph2 k hk)
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact RationalAIGProgram.prefix_valid p.program input aig hi k j
  · intro k hk
    change (RationalAIGProgram.«prefix» p.program input k aig).2.decls.size ≤ d.width
    have h := hGraph2 k hk
    omega
  · intro k
    exact UniformPointerCall.callFits_of_dimensions (description.recording.matches k)
      hFields.2.2.2.2.2.1 hFields.2.2.2.2.2.2.1 hFields.2.2.2.2.2.2.2.1 d.five_le_width
  · intro k
    have hLocalCost : (p.program.code k).operationCost ≤ d.cost :=
      (RationalAIGProgram.instructionCost_le p.program k).trans hCost
    exact UniformPointerCall.callRoom_of_operationCost (p.program.code k) d.cost
      (RationalAIGProgram.«prefix» p.program input k.val aig).2.decls.size hLocalCost
      (d.pointer_room _ (hNative k.val k.isLt.le))
  · intro k
    let old := RationalAIGProgram.«prefix» p.program input k.val aig
    let call := RationalAIGInstruction.callStage (p.program.code k) old.1 old.2
    have hCallSize := RationalAIGInstruction.callStage_size (p.program.code k) old.1 old.2
    have hLocalCost : (p.program.code k).operationCost ≤ d.cost :=
      (RationalAIGProgram.instructionCost_le p.program k).trans hCost
    have hProduct := Nat.mul_le_mul_left (5 * primitiveBudget U) hLocalCost
    apply d.arithmetic_room old.2.decls.size call.2.decls.size (hNative k.val k.isLt.le)
    change call.2.decls.size ≤ _ at hCallSize
    exact hCallSize.trans (Nat.add_le_add_left hProduct _)

/-- The complete actual uniform Program source agrees with the native
constructor using the closed resource ruler and only ordinary initial-data
hypotheses. No residual internal Bounds record is required. -/
theorem compile_correct (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (word : Word) (description : Describes C p word)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (initialNodes : ℕ) (hInitial : aig.decls.size ≤ initialNodes)
    (hi : ∀ j, ValidFraction aig (input j)) :
    let W := (parameters C p (UniformInput.encode C sourceBits) word K U initialNodes).width
    UniformProgramCompiler.compile backend
      (UniformProgramCompiler.requestCode (UniformInput.encode C sourceBits) word W input aig) =
        let r := RationalAIGProgram.compile p.program input aig
        pair (UniformFractionRegisters.encode W (List.ofFn r.1)) (UniformAIG.encode W r.2) := by
  exact UniformProgramCompiler.compile_correct backend hBackend C sourceBits p word description
    input aig hi (globalBounds C sourceBits p word description input aig initialNodes hInitial hi)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramResources
