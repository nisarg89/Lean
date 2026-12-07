import ArithmeticPrograms.Rational.UniformFractionRegisters
import ArithmeticPrograms.CircuitCompiler.UniformBooleanGateCompiler
import ArithmeticPrograms.WordPrograms.UniformVectorUpdate

/-!
# Actual FP source for a complete supplied Boolean circuit call

Input is `(graph,(circuitTable,inputFractionBank))`. A retained table,
a literal cursor, and a shared gate-reference vector form the loop state.
Each supplied gate is compiled once. The protected state cap makes the
function total and polynomial on malformed words as well. Canonical
construction agreement is proved separately by address induction.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanCall

open Complexity Complexity.Tactic.PolyTime UniformNatTable UniformCompilerTemplate

abbrev Word := List Bool

def retained (z : Word) : Word := pairFst z
def circuit (z : Word) : Word := pairFst (retained z)
def inputBank (z : Word) : Word := pairSnd (retained z)
def graph (z : Word) : Word := pairFst (pairSnd z)
def cursor (z : Word) : ℕ := (pairFst (pairSnd (pairSnd z))).length
def wires (z : Word) : Word := pairSnd (pairSnd (pairSnd z))
def bitWidth (z : Word) : ℕ := UniformFractionRegisters.bitWidth (inputBank z)
def gateField (z : Word) (i : ℕ) : ℕ := UniformBooleanCircuitTable.field (circuit z) (cursor z) i
def tag (z : Word) : ℕ := gateField z 0

def left (z : Word) : ℕ :=
  if tag z = 0 then 0 else if tag z = 1 then gateField z 1
  else UniformVectorTable.get (wires z) (gateField z 1)
def right (z : Word) : ℕ :=
  if 3 ≤ tag z ∧ tag z ≤ 5 then UniformVectorTable.get (wires z) (gateField z 2) else 0

def metadataField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then bitWidth z
  else if i = 1 then left z
  else if i = 2 then right z
  else if i < 3 + bitWidth z then
    UniformFractionRegisters.field (inputBank z) (gateField z 1) (1 + i - 3)
  else tag z

def prepare (z : Word) : Word :=
  pair (graph z) (UniformNatTable.produce (fun z => width (graph z))
    (fun z => 4 + bitWidth z) metadataField z)

def preparedTag (z : Word) : ℕ := slot (pairSnd z) (3 + wordWidth (pairSnd z))

@[polytime] theorem retained_mem_FP : retained ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem circuit_mem_FP : circuit ∈ FP := by polytime [circuit]
@[polytime] theorem inputBank_mem_FP : inputBank ∈ FP := by polytime [inputBank]
@[polytime] theorem graph_mem_FP : graph ∈ FP := by polytime [graph]
@[polytime] theorem cursor_unary : UnaryFn cursor := by polytime [cursor]
@[polytime] theorem wires_mem_FP : wires ∈ FP := by polytime [wires]
@[polytime] theorem bitWidth_unary : UnaryFn bitWidth :=
  UniformFractionRegisters.bitWidth_unary.comp inputBank_mem_FP
@[polytime] theorem gateField_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => gateField z (i z)) :=
  UniformBooleanCircuitTable.field_unary circuit_mem_FP cursor_unary hi
@[polytime] theorem tag_unary : UnaryFn tag := gateField_unary (UnaryFn.const 0)
@[polytime] theorem left_unary : UnaryFn left := by
  have h1 := gateField_unary (UnaryFn.const 1)
  have hWire := UniformNatTable.slot_computed_unary wires_mem_FP ((UnaryFn.const 1).add h1)
  exact UnaryFn.ite (FPPred.eq tag_unary (UnaryFn.const 0)) (UnaryFn.const 0)
    (UnaryFn.ite (FPPred.eq tag_unary (UnaryFn.const 1)) h1 hWire)
@[polytime] theorem right_unary : UnaryFn right := by
  have h2 := gateField_unary (UnaryFn.const 2)
  have hWire := UniformNatTable.slot_computed_unary wires_mem_FP ((UnaryFn.const 1).add h2)
  exact UnaryFn.ite ((FPPred.le (UnaryFn.const 3) tag_unary).and
    (FPPred.le tag_unary (UnaryFn.const 5))) hWire (UnaryFn.const 0)

@[polytime] theorem metadataField_unary : UnaryFn metadataField := by
  have hInput := UniformFractionRegisters.field_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP inputBank_mem_FP)
    ((gateField_unary (UnaryFn.const 1)).lift)
    (((UnaryFn.const 1).add UnaryFn.index).sub (UnaryFn.const 3))
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) bitWidth_unary.lift
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) left_unary.lift
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2)) right_unary.lift
        (UnaryFn.ite (FPPred.lt UnaryFn.index ((UnaryFn.const 3).add bitWidth_unary.lift))
          hInput tag_unary.lift)))

@[polytime] theorem prepare_mem_FP : prepare ∈ FP :=
  mem_FP_pair graph_mem_FP (UniformNatTable.produce_mem_FP (width_unary.comp graph_mem_FP)
    ((UnaryFn.const 4).add bitWidth_unary) metadataField_unary)

@[polytime] theorem preparedTag_unary : UnaryFn preparedTag := by
  unfold preparedTag
  apply slot_computed_unary Cobham.sndBlock_mem_FP
  polytime

/-- Actual native gate operation, followed by literal reference replacement. -/
def step (backend : WordBackend) (z : Word) : Word :=
  let reply := UniformBooleanGateCompiler.compile backend preparedTag (prepare z)
  let updated := UniformVectorTable.update (pair (wires z)
    (pair (List.replicate (cursor z) true) (pairFst reply)))
  pair (retained z) (pair (UniformAIG.resultGraph reply)
    (pair (List.replicate (cursor z + 1) true) updated))

def «initialize» (z : Word) : Word :=
  let retained := pairSnd z
  let initialWires := UniformVectorTable.produce
    (fun z => width (pairFst z))
    (fun z => UniformBooleanCircuitTable.gates (pairFst (pairSnd z)))
    (fun _ => 0) z
  pair retained (pair (pairFst z) (pair [] initialWires))

def count (z : Word) : ℕ := UniformBooleanCircuitTable.gates (pairFst (pairSnd z))
def cap (z : Word) : ℕ := 100000 * (z.length + 1) ^ 8

def run (backend : WordBackend) : Word → Word := UniformBoundedLoop.run (step backend) «initialize» count cap

/-- Collect literal supplied output references after the gate pass. -/
def outputField (u : Word) : ℕ :=
  let state := pairFst u
  let i := (pairSnd u).length
  UniformVectorTable.get (wires state) (UniformBooleanCircuitTable.output (circuit state) i)

def finish (z : Word) : Word :=
  pair (UniformVectorTable.produce (fun z => width (graph z))
    (fun z => UniformBooleanCircuitTable.outputs (circuit z)) outputField z) (graph z)

def compile (backend : WordBackend) (z : Word) : Word := finish (run backend z)

@[polytime] theorem step_mem_FP (backend : WordBackend) : step backend ∈ FP := by
  have hReply := mem_FP_comp prepare_mem_FP
    (UniformBooleanGateCompiler.compile_mem_FP backend preparedTag_unary)
  have hUpdate := mem_FP_comp
    (mem_FP_pair wires_mem_FP (mem_FP_pair cursor_unary.mem_FP
      (mem_FP_comp hReply Cobham.fstBlock_mem_FP))) UniformVectorTable.update_mem_FP
  unfold step
  polytime

@[polytime] theorem initialize_mem_FP : «initialize» ∈ FP := by
  have hZeros := UniformVectorTable.produce_mem_FP
    (width_unary.comp Cobham.fstBlock_mem_FP)
    (UniformBooleanCircuitTable.gates_unary.comp
      (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP)) (UnaryFn.const 0)
  unfold «initialize»
  polytime

@[polytime] theorem count_unary : UnaryFn count := by polytime [count]
@[polytime] theorem cap_unary : UnaryFn cap := by polytime [cap]
@[polytime] theorem run_mem_FP (backend : WordBackend) : run backend ∈ FP :=
  UniformBoundedLoop.run_mem_FP (step_mem_FP backend) initialize_mem_FP count_unary cap_unary

@[polytime] theorem outputField_unary : UnaryFn outputField := by
  have hOutput := UniformBooleanCircuitTable.output_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP circuit_mem_FP) UnaryFn.index
  have hWire := UniformNatTable.slot_computed_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP wires_mem_FP) ((UnaryFn.const 1).add hOutput)
  exact hWire

@[polytime] theorem finish_mem_FP : finish ∈ FP :=
  mem_FP_pair (UniformVectorTable.produce_mem_FP (width_unary.comp graph_mem_FP)
    (UniformBooleanCircuitTable.outputs_unary.comp circuit_mem_FP) outputField_unary) graph_mem_FP

/-- A complete actual all-word source machine for a supplied Boolean call. -/
theorem compile_mem_FP (backend : WordBackend) : compile backend ∈ FP :=
  mem_FP_comp (run_mem_FP backend) finish_mem_FP

end FairDivision.Optimization.UniformBooleanCall
