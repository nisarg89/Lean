import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInput
import ArithmeticPrograms.WordPrograms.UniformBooleanCall
import ArithmeticPrograms.Rational.UniformRationalInstructionFrame

/-!
# Actual retained predecessor/successor call source

Input pairs the original retained pointer table with an arithmetic instruction
frame. A pointer row gathers its literal argument registers, restricts the
retained Boolean circuit to its actual named output, and invokes the complete
address-ordered Boolean-call machine. Other rows return the existing false
reference and leave the graph unchanged. No pointer evaluation oracle occurs.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformNatTable
open UniformRationalProgramTable

abbrev Word := List Bool

def source (z : Word) : Word := pairFst z
def frame (z : Word) : Word := pairSnd z
def scalar (z : Word) (i : ℕ) : ℕ := UniformRationalInstructionFrame.scalar (frame z) i

def bits (z : Word) : ℕ := UniformInput.bits (source z)
def predecessor (z : Word) : Prop := scalar z 9 ≠ 0
instance (z : Word) : Decidable (predecessor z) := by
  unfold predecessor
  infer_instance

def gates (z : Word) : ℕ :=
  if predecessor z then UniformInput.predecessorGates (source z)
  else UniformInput.successorGates (source z)

def outputPosition (z : Word) : ℕ :=
  3 + bits z + (if predecessor z then bits z else 0) + scalar z 10

def gatePosition (z : Word) (i j : ℕ) : ℕ :=
  3 + 3 * bits z + (if predecessor z then 3 * UniformInput.successorGates (source z) else 0) + 3 * i + j

def circuitField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then bits z else if i = 1 then gates z else if i = 2 then 1
  else if i = 3 then slot (source z) (outputPosition z)
  else slot (source z) (gatePosition z ((i - 4) / 3) ((i - 4) % 3))

def circuitTable (z : Word) : Word :=
  UniformNatTable.produce
    (fun z => width (UniformRationalInstructionFrame.graph (frame z)))
    (fun z => 4 + 3 * gates z) circuitField z

/-- Arguments are gathered as literal shared registers. No truth-test gate
is generated until an actual Boolean input gate requests that argument. -/
def argumentField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let bank := UniformRationalInstructionFrame.cellBank (frame z)
  let U := UniformFractionRegisters.bitWidth bank
  if i = 0 then U else if i = 1 then bits z
  else
    let argument := (i - 2) / (1 + 2 * U)
    let column := (i - 2) % (1 + 2 * U)
    UniformFractionRegisters.field bank (scalar z (11 + argument)) column

def argumentBank (z : Word) : Word :=
  UniformNatTable.produce
    (fun z => width (UniformRationalInstructionFrame.graph (frame z)))
    (fun z => 2 + (1 + 2 * UniformFractionRegisters.bitWidth
      (UniformRationalInstructionFrame.cellBank (frame z))) * bits z) argumentField z

def request (z : Word) : Word :=
  pair (UniformRationalInstructionFrame.graph (frame z)) (pair (circuitTable z) (argumentBank z))

/-- Result pairs the actual updated graph with one unary raw fanin. -/
def compile (backend : UniformCompilerTemplate.WordBackend) (z : Word) : Word :=
  if scalar z 0 = pointerTag then
    let reply := UniformBooleanCall.compile backend (request z)
    pair (UniformAIG.resultGraph reply)
      (List.replicate (UniformVectorTable.get (pairFst reply) 0) true)
  else pair (UniformRationalInstructionFrame.graph (frame z)) []

@[polytime] theorem source_mem_FP : source ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem frame_mem_FP : frame ∈ FP := Cobham.sndBlock_mem_FP
@[polytime] theorem scalar_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => scalar z (i z)) := by
  apply UniformRationalProgramTable.recordField_unary
    (mem_FP_comp frame_mem_FP UniformRationalInstructionFrame.program_mem_FP)
    (UniformRationalInstructionFrame.row_unary.comp frame_mem_FP) hi
@[polytime] theorem bits_unary : UnaryFn bits := UniformInput.bits_unary.comp source_mem_FP
@[polytime] theorem predecessor_pred : FPPred predecessor := by
  unfold predecessor
  polytime
@[polytime] theorem gates_unary : UnaryFn gates := by
  unfold gates
  polytime
@[polytime] theorem outputPosition_unary : UnaryFn outputPosition := by
  unfold outputPosition
  polytime
@[polytime] theorem gatePosition_unary {i j : Word → ℕ} (hi : UnaryFn i) (hj : UnaryFn j) :
    UnaryFn (fun z => gatePosition z (i z) (j z)) := by
  unfold gatePosition
  polytime

@[polytime] theorem circuitField_unary : UnaryFn circuitField := by
  have hOutput := slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP source_mem_FP)
    outputPosition_unary.lift
  have hGatePosition : UnaryFn (fun u => gatePosition (pairFst u)
      (((pairSnd u).length - 4) / 3) (((pairSnd u).length - 4) % 3)) := by
    have hBits := bits_unary.lift
    have hPred := predecessor_pred.lift
    have hSucc := (UniformInput.successorGates_unary.comp source_mem_FP).lift
    unfold gatePosition
    polytime
  have hGate := slot_computed_unary (mem_FP_comp Cobham.fstBlock_mem_FP source_mem_FP) hGatePosition
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) bits_unary.lift
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) gates_unary.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2)) (UnaryFn.const 1)
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 3)) hOutput hGate)))

@[polytime] theorem circuitTable_mem_FP : circuitTable ∈ FP := by
  apply UniformNatTable.produce_mem_FP
  · exact width_unary.comp (mem_FP_comp frame_mem_FP UniformRationalInstructionFrame.graph_mem_FP)
  · exact (UnaryFn.const 4).add ((UnaryFn.const 3).mul gates_unary)
  · exact circuitField_unary

@[polytime] theorem argumentField_unary : UnaryFn argumentField := by
  have hBank : (fun u => UniformRationalInstructionFrame.cellBank (frame (pairFst u))) ∈ FP := by
    polytime
  have hU := UniformFractionRegisters.bitWidth_unary.comp hBank
  have hArgument := (UnaryFn.index.sub (UnaryFn.const 2)).div
    ((UnaryFn.const 1).add ((UnaryFn.const 2).mul hU))
  have hColumn := (UnaryFn.index.sub (UnaryFn.const 2)).mod
    ((UnaryFn.const 1).add ((UnaryFn.const 2).mul hU))
  have hArgRef := UniformRationalProgramTable.recordField_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP
      (mem_FP_comp frame_mem_FP UniformRationalInstructionFrame.program_mem_FP))
    ((UniformRationalInstructionFrame.row_unary.comp frame_mem_FP).lift)
    ((UnaryFn.const 11).add hArgument)
  have hValue := UniformFractionRegisters.field_unary hBank hArgRef hColumn
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hU
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) bits_unary.lift hValue)

@[polytime] theorem argumentBank_mem_FP : argumentBank ∈ FP := by
  apply UniformNatTable.produce_mem_FP
  · exact width_unary.comp (mem_FP_comp frame_mem_FP UniformRationalInstructionFrame.graph_mem_FP)
  · polytime
  · exact argumentField_unary

@[polytime] theorem request_mem_FP : request ∈ FP :=
  mem_FP_pair (mem_FP_comp frame_mem_FP UniformRationalInstructionFrame.graph_mem_FP)
    (mem_FP_pair circuitTable_mem_FP argumentBank_mem_FP)

attribute [local irreducible] UniformBooleanCall.compile request

set_option maxHeartbeats 900000 in
/-- Complete actual FP source for the pointer-call stage. -/
theorem compile_mem_FP (backend : UniformCompilerTemplate.WordBackend) : compile backend ∈ FP := by
  let reply (z : Word) := UniformBooleanCall.compile backend (request z)
  have hReply : reply ∈ FP := mem_FP_comp (f := request) (g := UniformBooleanCall.compile backend)
    request_mem_FP (UniformBooleanCall.compile_mem_FP backend)
  have hGraph : (fun z => UniformAIG.resultGraph (reply z)) ∈ FP :=
    mem_FP_comp (f := reply) (g := UniformAIG.resultGraph) hReply UniformAIG.resultGraph_mem_FP
  have hResult : (fun z => pairFst (reply z)) ∈ FP :=
    mem_FP_comp (f := reply) (g := pairFst) hReply Cobham.fstBlock_mem_FP
  have hWire : UnaryFn (fun z => UniformVectorTable.get (pairFst (reply z)) 0) :=
    (UniformVectorTable.get_unary (UnaryFn.const 0)).comp hResult
  let output (z : Word) := pair (UniformAIG.resultGraph (reply z))
    (List.replicate (UniformVectorTable.get (pairFst (reply z)) 0) true)
  let unchanged (z : Word) := pair (UniformRationalInstructionFrame.graph (frame z)) []
  have hOutput : output ∈ FP := mem_FP_pair hGraph hWire.mem_FP
  have hUnchanged : unchanged ∈ FP := mem_FP_pair
    (mem_FP_comp (f := frame) (g := UniformRationalInstructionFrame.graph)
      frame_mem_FP UniformRationalInstructionFrame.graph_mem_FP) (constFn_mem_FP [])
  have hChoice : (fun z => if scalar z 0 = pointerTag then output z else unchanged z) ∈ FP :=
    (FPPred.eq (scalar_unary (UnaryFn.const 0)) (UnaryFn.const pointerTag)).ite_mem_FP hOutput hUnchanged
  have hCompile : compile backend =
      fun z => if scalar z 0 = pointerTag then output z else unchanged z := by
    rfl
  rw [hCompile]
  exact hChoice

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformPointerCall
