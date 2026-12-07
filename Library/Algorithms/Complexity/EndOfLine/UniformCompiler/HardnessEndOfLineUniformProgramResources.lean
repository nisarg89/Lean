import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInput
import ArithmeticPrograms.CircuitCompiler.RationalAIGProgram
import ArithmeticPrograms.CircuitCompiler.UniformAIGBounds
import ArithmeticPrograms.Rational.UniformRationalProgramObservation

/-!
# A closed polynomial width ruler for the uniform field Program compiler

The ruler uses source dimensions, literal source/Program word lengths, an
initial-node bound, and the explicit cost bound `cells * (gs + gp + 2)`.
The source need not evaluate a rational Program or sum semantic instruction
costs. All canonical prefix graphs, shared raw addresses, Boolean calls and
subsequent fixed arithmetic macros fit this one ruler.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramResources

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime Std.Sat
open AIGRawBuilder AIGExpression RationalAIGMacros RationalCircuitProgram
open UniformRationalProgramTable

abbrev Word := List Bool

/-- The arithmetic charge is one per ordinary instruction and the actual
retained gate count plus one per pointer instruction. -/
def costBound (cells gs gp : ℕ) : ℕ := cells * (gs + gp + 2)

structure Parameters where
  atoms : ℕ
  wordWidth : ℕ
  initialNodes : ℕ
  programLength : ℕ
  sourceLength : ℕ
  inputs : ℕ
  outputs : ℕ
  cells : ℕ
  pointerBits : ℕ
  successorGates : ℕ
  predecessorGates : ℕ
  deriving DecidableEq, Repr

def Parameters.cost (d : Parameters) : ℕ := costBound d.cells d.successorGates d.predecessorGates

def Parameters.base (d : Parameters) : ℕ :=
  d.atoms + d.wordWidth + d.initialNodes + d.cost + d.programLength + d.sourceLength +
    d.inputs + d.outputs + d.cells + d.pointerBits + d.successorGates + d.predecessorGates + 2

/-- One explicit polynomial ruler is shared by all source stages. -/
def Parameters.width (d : Parameters) : ℕ := 1000000000 * d.base ^ 8

/-- Native prefix count before the current instruction. -/
def Parameters.nodeBound (d : Parameters) : ℕ :=
  d.initialNodes + 1024 * primitiveBudget d.wordWidth * (d.cost + 1) * (d.cells + 1)

/-- A common reserve covers a maximal pointer gate pass, then the fixed
arithmetic template for that instruction. -/
def Parameters.reserve (d : Parameters) : ℕ :=
  d.atoms + d.wordWidth + 2 * (d.nodeBound +
    5 * primitiveBudget d.wordWidth * (d.cost + 1) + primitiveBudget d.wordWidth * 1001 + 10)

variable {N gs gp K U inputs outputs cells : ℕ}

def parameters (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (sourceWord programWord : Word) (K U initialNodes : ℕ) : Parameters where
  atoms := K
  wordWidth := U
  initialNodes := initialNodes
  programLength := programWord.length
  sourceLength := sourceWord.length
  inputs := inputs
  outputs := outputs
  cells := p.cells
  pointerBits := N
  successorGates := gs
  predecessorGates := gp

/-- Actual all-word scalar data read by the source. -/
def sourceParameters (K U initialNodes : Word → ℕ) (source program : Word → Word)
    (z : Word) : Parameters where
  atoms := K z
  wordWidth := U z
  initialNodes := initialNodes z
  programLength := (program z).length
  sourceLength := (source z).length
  inputs := UniformRationalProgramTable.inputs (program z)
  outputs := UniformRationalProgramTable.outputs (program z)
  cells := UniformRationalProgramTable.cells (program z)
  pointerBits := UniformInput.bits (source z)
  successorGates := UniformInput.successorGates (source z)
  predecessorGates := UniformInput.predecessorGates (source z)

def widthSource (K U initialNodes : Word → ℕ) (source program : Word → Word)
    (z : Word) : ℕ := (sourceParameters K U initialNodes source program z).width

/-- This is a literal unary-time natural computation, including malformed
source words. Its loops never inspect rational field semantics. -/
@[polytime] theorem widthSource_unary {K U initialNodes : Word → ℕ} {source program : Word → Word}
    (hK : UnaryFn K) (hU : UnaryFn U) (hNodes : UnaryFn initialNodes)
    (hSource : source ∈ FP) (hProgram : program ∈ FP) :
    UnaryFn (widthSource K U initialNodes source program) := by
  have hProgramLength := UnaryFn.length hProgram
  have hSourceLength := UnaryFn.length hSource
  have hInputs := UniformRationalProgramTable.inputs_unary.comp hProgram
  have hOutputs := UniformRationalProgramTable.outputs_unary.comp hProgram
  have hCells := UniformRationalProgramTable.cells_unary.comp hProgram
  have hN := UniformInput.bits_unary.comp hSource
  have hSucc := UniformInput.successorGates_unary.comp hSource
  have hPred := UniformInput.predecessorGates_unary.comp hSource
  unfold widthSource sourceParameters Parameters.width Parameters.base Parameters.cost costBound
  polytime

/-- Exact specialization of the total source arithmetic to typed data. -/
theorem sourceParameters_eq {K U initialNodes : Word → ℕ} {source program : Word → Word}
    (z : Word) (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (description : Describes C p (program z))
    (hSource : source z = UniformInput.encode C sourceBits) :
    sourceParameters K U initialNodes source program z =
      parameters C p (source z) (program z) (K z) (U z) (initialNodes z) := by
  cases description with
  | mk recording hInputs hArity hCells hOutputs hOutput hCode =>
      simp [sourceParameters, parameters, hInputs, hOutputs, hCells, hSource]

/-- Each actual row costs at most the two retained gate counts plus two. -/
theorem instruction_cost_bound {C : EOLCircuitPair N gs gp} {record : Record}
    {op : Op inputs cells} (h : InstructionMatches C record op) :
    op.operationCost ≤ gs + gp + 2 := by
  cases h <;> simp [Op.operationCost] <;> omega

/-- The exact actual native Program cost has a closed syntactic bound that
is directly available from the public source and Program table headers. -/
theorem operationCost_bound (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (word : Word) (description : Describes C p word) :
    p.program.operationCost ≤ costBound p.cells gs gp := by
  unfold Program.operationCost costBound
  calc
    ∑ i : Fin p.cells, (p.program.code i).operationCost ≤
        ∑ _i : Fin p.cells, (gs + gp + 2) :=
      Finset.sum_le_sum (fun i _ => instruction_cost_bound (description.recording.matches i))
    _ = p.cells * (gs + gp + 2) := by simp

namespace Parameters

variable (d : Parameters)

@[simp] theorem base_two_le : 2 ≤ d.base := by unfold base; omega

theorem scalar_bounds :
    d.atoms ≤ d.base ∧ d.wordWidth + 1 ≤ d.base ∧ d.initialNodes ≤ d.base ∧
      d.cost + 1 ≤ d.base ∧ d.cells + 1 ≤ d.base ∧ d.programLength ≤ d.base ∧
      d.sourceLength ≤ d.base ∧ d.inputs ≤ d.base ∧ d.outputs ≤ d.base ∧
      d.pointerBits ≤ d.base ∧ d.successorGates ≤ d.base ∧ d.predecessorGates ≤ d.base := by
  unfold base
  omega

theorem base_le_width : d.base ≤ d.width := by
  have hPositive : 0 < d.base := by have := d.base_two_le; omega
  have hPower : d.base ≤ d.base ^ 8 := by
    simpa using Nat.pow_le_pow_right hPositive (show 1 ≤ 8 by omega)
  unfold width
  omega

theorem five_le_width : 5 ≤ d.width := by
  have hPositive : 0 < d.base ^ 8 := by have := d.base_two_le; positivity
  unfold width
  omega

private theorem power_bounds :
    d.base ≤ d.base ^ 4 ∧ d.base ^ 2 ≤ d.base ^ 4 ∧
      d.base ^ 3 ≤ d.base ^ 4 ∧ d.base ^ 4 ≤ d.base ^ 8 := by
  have hp : 0 < d.base := by have := d.base_two_le; omega
  constructor
  · simpa using Nat.pow_le_pow_right hp (show 1 ≤ 4 by omega)
  constructor
  · exact Nat.pow_le_pow_right hp (by omega)
  constructor
  · exact Nat.pow_le_pow_right hp (by omega)
  · exact Nat.pow_le_pow_right hp (by omega)

/-- The largest native Program prefix has degree four in the explicit sum
ruler, before the final fixed-factor/power-eight reserve is applied. -/
theorem nodeBound_le : d.nodeBound ≤ 40961 * d.base ^ 4 := by
  rcases d.scalar_bounds with ⟨hK, hU, hInitial, hCost, hCells, hRest⟩
  have hU2 : (d.wordWidth + 1) ^ 2 ≤ d.base ^ 2 := Nat.pow_le_pow_left hU 2
  have hProduct : (d.wordWidth + 1) ^ 2 * (d.cost + 1) * (d.cells + 1) ≤ d.base ^ 4 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hU2 hCost) hCells
    convert h using 1 <;> ring
  have hInitial4 : d.initialNodes ≤ d.base ^ 4 := hInitial.trans d.power_bounds.1
  calc
    d.nodeBound = d.initialNodes +
        40960 * ((d.wordWidth + 1) ^ 2 * (d.cost + 1) * (d.cells + 1)) := by
      unfold nodeBound primitiveBudget
      ring
    _ ≤ d.base ^ 4 + 40960 * d.base ^ 4 :=
      Nat.add_le_add hInitial4 (Nat.mul_le_mul_left _ hProduct)
    _ = 40961 * d.base ^ 4 := by ring

private theorem pointerWork_le :
    5 * primitiveBudget d.wordWidth * (d.cost + 1) ≤ 200 * d.base ^ 4 := by
  have hU : d.wordWidth + 1 ≤ d.base := d.scalar_bounds.2.1
  have hCost : d.cost + 1 ≤ d.base := d.scalar_bounds.2.2.2.1
  have hU2 : (d.wordWidth + 1) ^ 2 ≤ d.base ^ 2 := Nat.pow_le_pow_left hU 2
  have hProduct : (d.wordWidth + 1) ^ 2 * (d.cost + 1) ≤ d.base ^ 3 := by
    convert Nat.mul_le_mul hU2 hCost using 1 <;> ring
  calc
    5 * primitiveBudget d.wordWidth * (d.cost + 1) =
        200 * ((d.wordWidth + 1) ^ 2 * (d.cost + 1)) := by unfold primitiveBudget; ring
    _ ≤ 200 * d.base ^ 3 := Nat.mul_le_mul_left _ hProduct
    _ ≤ 200 * d.base ^ 4 := Nat.mul_le_mul_left _ d.power_bounds.2.2.1

private theorem arithmeticWork_le :
    primitiveBudget d.wordWidth * 1001 ≤ 40040 * d.base ^ 4 := by
  have hU : d.wordWidth + 1 ≤ d.base := d.scalar_bounds.2.1
  have hU2 : (d.wordWidth + 1) ^ 2 ≤ d.base ^ 2 := Nat.pow_le_pow_left hU 2
  calc
    primitiveBudget d.wordWidth * 1001 = 40040 * (d.wordWidth + 1) ^ 2 := by
      unfold primitiveBudget
      ring
    _ ≤ 40040 * d.base ^ 2 := Nat.mul_le_mul_left _ hU2
    _ ≤ 40040 * d.base ^ 4 := Nat.mul_le_mul_left _ d.power_bounds.2.1

/-- One explicit inequality supplies every local graph-construction room
premise, including the arithmetic stage after the actual pointer pass. -/
theorem reserve_le_width : d.reserve ≤ d.width := by
  have hK : d.atoms ≤ d.base ^ 4 := d.scalar_bounds.1.trans d.power_bounds.1
  have hU : d.wordWidth ≤ d.base ^ 4 := by
    have h := d.scalar_bounds.2.1.trans d.power_bounds.1
    omega
  have hOne : 1 ≤ d.base ^ 4 := Nat.one_le_pow 4 d.base (by have := d.base_two_le; omega)
  have hEnvelope : d.reserve ≤ 162424 * d.base ^ 4 := by
    have hNodes := d.nodeBound_le
    have hCall := d.pointerWork_le
    have hArithmetic := d.arithmeticWork_le
    unfold reserve
    omega
  calc
    d.reserve ≤ 162424 * d.base ^ 4 := hEnvelope
    _ ≤ 162424 * d.base ^ 8 := Nat.mul_le_mul_left _ d.power_bounds.2.2.2
    _ ≤ d.width := by unfold width; omega

/-- The original native graph, every native prefix, and every raw fanin
fit whenever their ordinary node bound is at most `nodeBound`. -/
theorem graph_room (nodes : ℕ) (hNodes : nodes ≤ d.nodeBound) :
    2 * (nodes + 1) ≤ d.width := by
  have h := d.reserve_le_width
  unfold reserve at h
  omega

/-- Room for an actual pointer pass charged by the complete Program cost. -/
theorem pointer_room (nodes : ℕ) (hNodes : nodes ≤ d.nodeBound) :
    d.atoms + d.wordWidth +
      2 * (nodes + 5 * primitiveBudget d.wordWidth * d.cost + 10) ≤ d.width := by
  have h := d.reserve_le_width
  have hMonotone : 5 * primitiveBudget d.wordWidth * d.cost ≤
      5 * primitiveBudget d.wordWidth * (d.cost + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  unfold reserve at h
  omega

/-- The next arithmetic source uses its existing fixed expression-size
bound 1000, with one further primitive reserve. -/
theorem arithmetic_room (nodes callNodes : ℕ) (hNodes : nodes ≤ d.nodeBound)
    (hCall : callNodes ≤ nodes + 5 * primitiveBudget d.wordWidth * d.cost) :
    d.atoms + d.wordWidth + 2 * (callNodes + primitiveBudget d.wordWidth * 1001 + 10) ≤ d.width := by
  have h := d.reserve_le_width
  have hMonotone : 5 * primitiveBudget d.wordWidth * d.cost ≤
      5 * primitiveBudget d.wordWidth * (d.cost + 1) :=
    Nat.mul_le_mul_left _ (Nat.le_succ _)
  unfold reserve at h
  omega

end Parameters

/-- Literal unary table width is always bounded by the whole table word,
including on malformed inputs. -/
theorem tableWidth_le_length (word : Word) : UniformNatTable.width word ≤ word.length :=
  Complexity.pairFst_length_le word

/-- The actual graph prefix fits the closed syntactic node bound. -/
theorem prefix_nodeBound (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (sourceWord programWord : Word) (description : Describes C p programWord)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (initialNodes : ℕ) (hInitial : aig.decls.size ≤ initialNodes) (k : ℕ) (hk : k ≤ p.cells) :
    (RationalAIGProgram.«prefix» p.program input k aig).2.decls.size ≤
      (parameters C p sourceWord programWord K U initialNodes).nodeBound := by
  have hNative := RationalAIGProgram.prefix_size p.program input k aig
  have hCost := operationCost_bound C p programWord description
  have hProduct := Nat.mul_le_mul (Nat.succ_le_succ hCost) (Nat.succ_le_succ hk)
  have hGrowth := Nat.mul_le_mul_left (1024 * primitiveBudget U) hProduct
  change _ ≤ initialNodes + 1024 * primitiveBudget U * (costBound p.cells gs gp + 1) * (p.cells + 1)
  nlinarith

/-- Every actual prefix graph has a literal encodable declaration/cache
bank under the same global width, including incomplete native caches. -/
theorem prefix_graph_fits (C : EOLCircuitPair N gs gp) (p : Fragment inputs outputs)
    (sourceWord programWord : Word) (description : Describes C p programWord)
    (input : Fin inputs → FractionRegister U) (aig : AIG (Fin K))
    (initialNodes : ℕ) (hInitial : aig.decls.size ≤ initialNodes) (k : ℕ) (hk : k ≤ p.cells) :
    UniformAIG.Fits (parameters C p sourceWord programWord K U initialNodes).width
      (RationalAIGProgram.«prefix» p.program input k aig).2 := by
  let d := parameters C p sourceWord programWord K U initialNodes
  apply UniformAIG.fits_of_size
  · exact d.scalar_bounds.1.trans d.base_le_width
  · exact d.graph_room _ (prefix_nodeBound C p sourceWord programWord description input aig initialNodes hInitial k hk)

/-- Canonical source specialization of the literal unary ruler function. -/
theorem widthSource_eq {K U initialNodes : Word → ℕ} {source program : Word → Word}
    (z : Word) (C : EOLCircuitPair N gs gp) (sourceBits : Fin N → Bool)
    (p : Fragment inputs outputs) (description : Describes C p (program z))
    (hSource : source z = UniformInput.encode C sourceBits) :
    widthSource K U initialNodes source program z =
      (parameters C p (source z) (program z) (K z) (U z) (initialNodes z)).width := by
  rw [widthSource, sourceParameters_eq z C sourceBits p description hSource]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramResources
