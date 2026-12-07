import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformPointerCallCorrectness
import ArithmeticPrograms.WordPrograms.UniformRegisterBounds
import ArithmeticPrograms.CircuitCompiler.RationalAIGProgram

/-!
# Pointer-call local premises from ordinary Program resource bounds

The native-agreement theorem's fits are consequences of dimensions and raw
address validity. Its gate-pass room follows from the same aggregate native
operation count charged by the rational Program compiler. No additional
semantic or uniformity premise is introduced by a retained pointer call.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall

open FairDivision.Optimization Complexity Std.Sat AIGRawBuilder RationalAIGMacros
open AIGExpression RationalCircuitProgram UniformRationalProgramTable UniformCompilerTemplate

variable {N gs gp K U W inputs cells outputs : ℕ}

/-- All actual retained circuit dimensions and gate tags fit one common
unary ruler. Arithmetic rows require no supplied circuit table. -/
theorem callFits_of_dimensions {C : EOLCircuitPair N gs gp} {record : Record}
    {op : Op inputs cells} (hMatch : InstructionMatches C record op)
    (hN : N ≤ W) (hSucc : gs ≤ W) (hPred : gp ≤ W) (hTags : 5 ≤ W) :
    CallFits W op := by
  cases hMatch <;> try trivial
  · exact UniformBooleanCircuitTable.fits_of_dimensions _ W hN (by omega) hSucc hTags
  · exact UniformBooleanCircuitTable.fits_of_dimensions _ W hN (by omega) hPred hTags

/-- The literal Boolean-pass work is bounded by its actual instruction
cost, which counts the supplied gate table exactly once. -/
theorem callRoom_of_operationCost (op : Op inputs cells) (budget size : ℕ)
    (hCost : op.operationCost ≤ budget)
    (hRoom : K + U + 2 * (size + 5 * primitiveBudget U * budget + 10) ≤ W) :
    CallRoom K U W size op := by
  cases op <;> try trivial
  rename_i arity gates C hScoped args
  simp only [Op.operationCost] at hCost
  change K + U + 2 * (size + 5 * primitiveBudget U * (gates + 1) + 10) ≤ W
  have hProduct := Nat.mul_le_mul_left (5 * primitiveBudget U) hCost
  omega

/-- Current shared-cell fits follow directly from graph validity; this also
covers unused cells initialized to the actual encoded zero fraction. -/
theorem cellBank_fits (aig : AIG (Fin K)) (cell : Fin cells → FractionRegister U)
    (hU : U ≤ W) (hCells : cells ≤ W) (hSize : 2 * aig.decls.size ≤ W)
    (hValid : ∀ a, ValidFraction aig (cell a)) :
    UniformFractionRegisters.Fits W (List.ofFn cell) := by
  apply UniformFractionRegisters.fits_of_valid aig _ hU (by simpa using hCells) hSize
  intro r hr
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hr
  exact hValid a

/-- Exact current-row native agreement with all table fits discharged.
`budget` can be the complete Program operation count; no separate bound
needs to be maintained for each pointer instruction. -/
theorem callStage_code_of_resources (backend : WordBackend) (hBackend : backend.Correct)
    {C : EOLCircuitPair N gs gp} {sourceBits : Fin N → Bool} {record : Record}
    {op : Op inputs cells} {z : List Bool} {aig : AIG (Fin K)}
    {cell : Fin cells → FractionRegister U}
    (hMatch : InstructionMatches C record op)
    (h : Agrees (W := W) C sourceBits record z aig cell)
    (hN : N ≤ W) (hSucc : gs ≤ W) (hPred : gp ≤ W) (hTags : 5 ≤ W)
    (hCells : cells ≤ W) (hValid : ∀ a, ValidFraction aig (cell a))
    (budget : ℕ) (hCost : op.operationCost ≤ budget)
    (hRoom : K + U + 2 * (aig.decls.size + 5 * primitiveBudget U * budget + 10) ≤ W) :
    compile backend z =
      let r := RationalAIGInstruction.callStage op cell aig
      pair (UniformAIG.encode W r.2) (List.replicate r.1.val true) := by
  have hU : U ≤ W := by omega
  have hSize : 2 * aig.decls.size ≤ W := by omega
  exact callStage_code backend hBackend hMatch h
    (callFits_of_dimensions hMatch hN hSucc hPred hTags)
    (cellBank_fits aig cell hU hCells hSize hValid) hValid
    (callRoom_of_operationCost op budget aig.decls.size hCost hRoom)

/-- Program-level current-row form. The charged local gate count is bounded
by the Program's actual finite sum, rather than a syntactic circuit oracle. -/
theorem callStage_code_of_program_resources (backend : WordBackend) (hBackend : backend.Correct)
    (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (programWord z : List Bool)
    (description : Describes C p programWord) (i : Fin p.cells)
    (aig : AIG (Fin K)) (cell : Fin p.cells → FractionRegister U)
    (hSource : source z = UniformInput.encode C sourceBits)
    (hGraph : UniformRationalInstructionFrame.graph (frame z) = UniformAIG.encode W aig)
    (hBank : UniformRationalInstructionFrame.cellBank (frame z) =
      UniformFractionRegisters.encode W (List.ofFn cell))
    (hProgram : UniformRationalInstructionFrame.program (frame z) = programWord)
    (hRow : UniformRationalInstructionFrame.row (frame z) = i.val)
    (hN : N ≤ W) (hSucc : gs ≤ W) (hPred : gp ≤ W) (hTags : 5 ≤ W)
    (hCells : p.cells ≤ W) (hValid : ∀ a, ValidFraction aig (cell a))
    (hRoom : K + U + 2 * (aig.decls.size +
      5 * primitiveBudget U * p.program.operationCost + 10) ≤ W) :
    compile backend z =
      let r := RationalAIGInstruction.callStage (p.program.code i) cell aig
      pair (UniformAIG.encode W r.2) (List.replicate r.1.val true) := by
  exact callStage_code_of_resources backend hBackend (description.recording.matches i)
    (Agrees.of_describes C sourceBits p programWord z description i aig cell
      hSource hGraph hBank hProgram hRow) hN hSucc hPred hTags hCells hValid
    p.program.operationCost (RationalAIGProgram.instructionCost_le p.program i) hRoom

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall
