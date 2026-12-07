import Algorithms.Complexity.EndOfLine.UniformExecution.HardnessEndOfLineUniformPointerCall

/-!
# Actual uniform finite source for the complete rational program compiler

Input is `(retainedPointers,(program,(inputRegisterBank,graph)))`.
The loop retains the program and original coordinate registers, updates one
literal fraction register per instruction, and carries the actual AIG table.
Each instruction first performs its actual Boolean call, when present, and
then invokes the fixed arithmetic macro source. All source operations have
machine-based FP proofs. A protected polynomial cap totalizes malformed data.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler

open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformNatTable
open UniformCompilerTemplate

abbrev Word := List Bool

/-- Persistent state: pointers, program, original input bank, graph, cursor,
and the address bank of all rational program cells. -/
def pointers (z : Word) : Word := pairFst z
def program (z : Word) : Word := pairFst (pairSnd z)
def inputs (z : Word) : Word := pairFst (pairSnd (pairSnd z))
def graph (z : Word) : Word := pairFst (pairSnd (pairSnd (pairSnd z)))
def stateTail (z : Word) : Word := pairSnd (pairSnd (pairSnd (pairSnd z)))
def cursor (z : Word) : ℕ := (pairFst (stateTail z)).length
def cells (z : Word) : Word := pairSnd (stateTail z)

/-- Only literal old addresses enter the instruction frame. -/
def instructionFrame (z : Word) : Word :=
  pair (graph z) (pair (program z) (pair (inputs z)
    (pair (cells z) (pair (List.replicate (cursor z) true) []))))

/-- Reframe with the actual Boolean-call graph and actual returned fanin. -/
def arithmeticFrame (z call : Word) : Word :=
  pair (pairFst call) (pair (program z) (pair (inputs z)
    (pair (cells z) (pair (List.replicate (cursor z) true) (pairSnd call)))))

def step (backend : WordBackend) (z : Word) : Word :=
  let call := UniformPointerCall.compile backend (pair (pointers z) (instructionFrame z))
  let answer := UniformRationalInstructionFrame.arithmetic backend (arithmeticFrame z call)
  let bank := UniformFractionRegisters.update
    (pair (cells z) (pair (List.replicate (cursor z) true) (pairFst answer)))
  pair (pointers z) (pair (program z) (pair (inputs z)
    (pair (UniformAIG.resultGraph answer) (pair (List.replicate (cursor z + 1) true) bank))))

/-- Request readers, before inserting the mutable cursor and cell bank. -/
def requestInputs (z : Word) : Word := pairFst (pairSnd (pairSnd z))
def requestGraph (z : Word) : Word := pairSnd (pairSnd (pairSnd z))

def zeroField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let U := UniformFractionRegisters.bitWidth (requestInputs z)
  if i = 0 then U
  else if i = 1 then UniformRationalProgramTable.cells (program z)
  else if (i - 2) % (1 + 2 * U) = 1 + U then 1 else 0

def zeroBank (z : Word) : Word :=
  UniformNatTable.produce (fun z => width (requestGraph z))
    (fun z => 2 + (1 + 2 * UniformFractionRegisters.bitWidth (requestInputs z)) *
      UniformRationalProgramTable.cells (program z)) zeroField z

def «initialize» (z : Word) : Word :=
  pair (pointers z) (pair (program z) (pair (requestInputs z)
    (pair (requestGraph z) (pair [] (zeroBank z)))))

def count (z : Word) : ℕ := UniformRationalProgramTable.cells (program z)
def cap (z : Word) : ℕ := 10000000 * (z.length + 1) ^ 8

def run (backend : WordBackend) : Word → Word :=
  UniformBoundedLoop.run (step backend) «initialize» count cap

/-- Select final registers by their literal output references. -/
def outputField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let U := UniformFractionRegisters.bitWidth (inputs z)
  if i = 0 then U
  else if i = 1 then UniformRationalProgramTable.outputs (program z)
  else UniformFractionRegisters.field (cells z)
    (UniformRationalProgramTable.outputRef (program z) ((i - 2) / (1 + 2 * U)))
    ((i - 2) % (1 + 2 * U))

def finish (z : Word) : Word :=
  pair (UniformNatTable.produce (fun z => width (graph z))
    (fun z => 2 + (1 + 2 * UniformFractionRegisters.bitWidth (inputs z)) *
      UniformRationalProgramTable.outputs (program z)) outputField z) (graph z)

def compile (backend : WordBackend) (z : Word) : Word := finish (run backend z)

@[polytime] theorem pointers_mem_FP : pointers ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem program_mem_FP : program ∈ FP := by polytime [program]
@[polytime] theorem inputs_mem_FP : inputs ∈ FP := by polytime [inputs]
@[polytime] theorem graph_mem_FP : graph ∈ FP := by polytime [graph]
@[polytime] theorem cursor_unary : UnaryFn cursor := by polytime [cursor, stateTail]
@[polytime] theorem cells_mem_FP : cells ∈ FP := by polytime [cells, stateTail]
@[polytime] theorem requestInputs_mem_FP : requestInputs ∈ FP := by polytime [requestInputs]
@[polytime] theorem requestGraph_mem_FP : requestGraph ∈ FP := by polytime [requestGraph]

@[polytime] theorem instructionFrame_mem_FP : instructionFrame ∈ FP := by
  unfold instructionFrame
  polytime

@[polytime] theorem arithmeticFrame_mem_FP {call : Word → Word} (hc : call ∈ FP) :
    (fun z => arithmeticFrame z (call z)) ∈ FP := by
  unfold arithmeticFrame
  polytime

@[polytime] theorem step_mem_FP (backend : WordBackend) : step backend ∈ FP := by
  have hCall := mem_FP_comp (mem_FP_pair pointers_mem_FP instructionFrame_mem_FP)
    (UniformPointerCall.compile_mem_FP backend)
  have hAnswer := mem_FP_comp (arithmeticFrame_mem_FP hCall)
    (UniformRationalInstructionFrame.arithmetic_mem_FP backend)
  have hBank := mem_FP_comp (mem_FP_pair cells_mem_FP
    (mem_FP_pair cursor_unary.mem_FP (mem_FP_comp hAnswer Cobham.fstBlock_mem_FP)))
      UniformFractionRegisters.update_mem_FP
  unfold step
  polytime

@[polytime] theorem zeroField_unary : UnaryFn zeroField := by
  have hU := (UniformFractionRegisters.bitWidth_unary.comp requestInputs_mem_FP).lift
  have hCells := (UniformRationalProgramTable.cells_unary.comp program_mem_FP).lift
  have hColumn := (UnaryFn.index.sub (UnaryFn.const 2)).mod
    ((UnaryFn.const 1).add ((UnaryFn.const 2).mul hU))
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hU
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hCells
      (UnaryFn.ite (FPPred.eq hColumn ((UnaryFn.const 1).add hU)) (UnaryFn.const 1) (UnaryFn.const 0)))
@[polytime] theorem zeroBank_mem_FP : zeroBank ∈ FP := by
  apply UniformNatTable.produce_mem_FP
  · exact width_unary.comp requestGraph_mem_FP
  · polytime
  · exact zeroField_unary
@[polytime] theorem initialize_mem_FP : «initialize» ∈ FP := by
  unfold «initialize»
  polytime
@[polytime] theorem count_unary : UnaryFn count := by polytime [count]
@[polytime] theorem cap_unary : UnaryFn cap := by polytime [cap]
@[polytime] theorem run_mem_FP (backend : WordBackend) : run backend ∈ FP :=
  UniformBoundedLoop.run_mem_FP (step_mem_FP backend) initialize_mem_FP count_unary cap_unary

@[polytime] theorem outputField_unary : UnaryFn outputField := by
  have hU := (UniformFractionRegisters.bitWidth_unary.comp inputs_mem_FP).lift
  have hRow := (UnaryFn.index.sub (UnaryFn.const 2)).div
    ((UnaryFn.const 1).add ((UnaryFn.const 2).mul hU))
  have hColumn := (UnaryFn.index.sub (UnaryFn.const 2)).mod
    ((UnaryFn.const 1).add ((UnaryFn.const 2).mul hU))
  have hOutput := UniformRationalProgramTable.outputRef_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP program_mem_FP) hRow
  have hField := UniformFractionRegisters.field_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP cells_mem_FP) hOutput hColumn
  have hOutputs := (UniformRationalProgramTable.outputs_unary.comp program_mem_FP).lift
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hU
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hOutputs hField)

@[polytime] theorem finish_mem_FP : finish ∈ FP := by
  exact mem_FP_pair (UniformNatTable.produce_mem_FP (width_unary.comp graph_mem_FP)
    (by polytime) outputField_unary) graph_mem_FP

/-- Complete all-word FP source constructor. The canonical agreement theorem
identifies its actual output with the native shared-register compiler. -/
theorem compile_mem_FP (backend : WordBackend) : compile backend ∈ FP :=
  mem_FP_comp (run_mem_FP backend) finish_mem_FP

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformProgramCompiler
