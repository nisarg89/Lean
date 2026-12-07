import ArithmeticPrograms.Rational.UniformFractionRegisters

/-!
# Actual operand gathering for one uniform rational instruction

The context is `(graph,(program,(inputs,(cells,(row,callReply)))))`.
The row and call reply are unary words. The output retains the graph and
produces the immutable arithmetic metadata expected by the fixed templates.
Coordinates read the original input register bank; arithmetic reads the
shared cell register bank. No arithmetic value is decoded or recomputed.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalInstructionFrame

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder RationalAIGMacros
open UniformNatTable UniformRationalProgramTable

abbrev Word := List Bool

def graph (z : Word) : Word := pairFst z
def program (z : Word) : Word := pairFst (pairSnd z)
def inputBank (z : Word) : Word := pairFst (pairSnd (pairSnd z))
def cellBank (z : Word) : Word := pairFst (pairSnd (pairSnd (pairSnd z)))
def tail (z : Word) : Word := pairSnd (pairSnd (pairSnd (pairSnd z)))
def row (z : Word) : ℕ := (pairFst (tail z)).length
def callReply (z : Word) : ℕ := (pairSnd (tail z)).length

def scalar (z : Word) (i : ℕ) : ℕ := recordField (program z) (row z) i
def opcode (z : Word) : ℕ := scalar z 0
def bitWidth (z : Word) : ℕ := UniformFractionRegisters.bitWidth (inputBank z)
def registerStride (z : Word) : ℕ := 1 + 2 * bitWidth z

def operandBank (z : Word) (operand : ℕ) : Word :=
  if operand = 0 ∧ opcode z = coordinateTag then inputBank z else cellBank z

def operandIndex (z : Word) (operand : ℕ) : ℕ :=
  scalar z (if operand = 0 then 4 else if operand = 1 then 5 else 6)

def operandField (z : Word) (operand column : ℕ) : ℕ :=
  UniformFractionRegisters.field (operandBank z operand) (operandIndex z operand) column

/-- A final unused metadata field retains the dynamic opcode. -/
def field (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = 0 then bitWidth z
  else if i = 1 then if opcode z = literalTag then scalar z 1 else callReply z
  else if i = 2 then scalar z 2
  else if i = 3 then scalar z 3
  else if i < 4 + 3 * registerStride z then
    operandField z ((i - 4) / registerStride z) ((i - 4) % registerStride z)
  else opcode z

def prepare (z : Word) : Word :=
  pair (graph z) (UniformNatTable.produce (fun z => width (graph z))
    (fun z => 5 + 3 * registerStride z) field z)

def preparedOpcode (z : Word) : ℕ :=
  slot (pairSnd z) (4 + 3 * (1 + 2 * slot (pairSnd z) 0))

@[polytime] theorem graph_mem_FP : graph ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem program_mem_FP : program ∈ FP := by polytime [program]
@[polytime] theorem inputBank_mem_FP : inputBank ∈ FP := by polytime [inputBank]
@[polytime] theorem cellBank_mem_FP : cellBank ∈ FP := by polytime [cellBank]
@[polytime] theorem row_unary : UnaryFn row := by polytime [row, tail]
@[polytime] theorem callReply_unary : UnaryFn callReply := by polytime [callReply, tail]
@[polytime] theorem scalar_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => scalar z (i z)) :=
  recordField_unary program_mem_FP row_unary hi
@[polytime] theorem opcode_unary : UnaryFn opcode := scalar_unary (UnaryFn.const 0)
@[polytime] theorem bitWidth_unary : UnaryFn bitWidth :=
  UniformFractionRegisters.bitWidth_unary.comp inputBank_mem_FP
@[polytime] theorem registerStride_unary : UnaryFn registerStride := by polytime [registerStride]

@[polytime] theorem operandBank_mem_FP {i : Word → ℕ} (hi : UnaryFn i) :
    (fun z => operandBank z (i z)) ∈ FP := by
  unfold operandBank
  polytime

@[polytime] theorem operandIndex_unary {i : Word → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => operandIndex z (i z)) := by
  apply scalar_unary
  exact UnaryFn.ite (FPPred.eq hi (UnaryFn.const 0)) (UnaryFn.const 4)
    (UnaryFn.ite (FPPred.eq hi (UnaryFn.const 1)) (UnaryFn.const 5) (UnaryFn.const 6))

@[polytime] theorem operandField_unary {i c : Word → ℕ} (hi : UnaryFn i) (hc : UnaryFn c) :
    UnaryFn (fun z => operandField z (i z) (c z)) :=
  UniformFractionRegisters.field_unary (operandBank_mem_FP hi) (operandIndex_unary hi) hc

@[polytime] theorem field_unary : UnaryFn field := by
  have hOp := opcode_unary.lift
  have hWidth := bitWidth_unary.lift
  have hStride := registerStride_unary.lift
  have hLiteralSign := (scalar_unary (UnaryFn.const 1)).lift
  have hLiteralNum := (scalar_unary (UnaryFn.const 2)).lift
  have hLiteralDen := (scalar_unary (UnaryFn.const 3)).lift
  have hCall := callReply_unary.lift
  have hOperand := (UnaryFn.index.sub (UnaryFn.const 4)).div hStride
  have hColumn := (UnaryFn.index.sub (UnaryFn.const 4)).mod hStride
  have hBank : (fun u => operandBank (pairFst u)
      (((pairSnd u).length - 4) / registerStride (pairFst u))) ∈ FP := by
    have hChoose := (FPPred.eq hOperand (UnaryFn.const 0)).and
      (FPPred.eq hOp (UnaryFn.const coordinateTag))
    have hInput : (fun u => inputBank (pairFst u)) ∈ FP :=
      mem_FP_comp (f := pairFst) (g := inputBank) Cobham.fstBlock_mem_FP inputBank_mem_FP
    have hCells : (fun u => cellBank (pairFst u)) ∈ FP :=
      mem_FP_comp (f := pairFst) (g := cellBank) Cobham.fstBlock_mem_FP cellBank_mem_FP
    exact hChoose.ite_mem_FP hInput hCells
  have hReference := UniformRationalProgramTable.recordField_unary
    (mem_FP_comp Cobham.fstBlock_mem_FP program_mem_FP) row_unary.lift
    (UnaryFn.ite (FPPred.eq hOperand (UnaryFn.const 0)) (UnaryFn.const 4)
      (UnaryFn.ite (FPPred.eq hOperand (UnaryFn.const 1)) (UnaryFn.const 5) (UnaryFn.const 6)))
  have hOperands : UnaryFn (fun u => operandField (pairFst u)
      (((pairSnd u).length - 4) / registerStride (pairFst u))
      (((pairSnd u).length - 4) % registerStride (pairFst u))) :=
    UniformFractionRegisters.field_unary hBank hReference hColumn
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hWidth
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1))
      (UnaryFn.ite (FPPred.eq hOp (UnaryFn.const literalTag)) hLiteralSign hCall)
      (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 2)) hLiteralNum
        (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 3)) hLiteralDen
          (UnaryFn.ite (FPPred.lt UnaryFn.index ((UnaryFn.const 4).add
            ((UnaryFn.const 3).mul hStride))) hOperands hOp))))

@[polytime] theorem prepare_mem_FP : prepare ∈ FP := by
  exact mem_FP_pair graph_mem_FP (UniformNatTable.produce_mem_FP
    (width_unary.comp graph_mem_FP)
    ((UnaryFn.const 5).add ((UnaryFn.const 3).mul registerStride_unary)) field_unary)

@[polytime] theorem preparedOpcode_unary : UnaryFn preparedOpcode := by
  unfold preparedOpcode
  apply slot_computed_unary Cobham.sndBlock_mem_FP
  polytime

/-- Full instruction arithmetic after the actual pointer-call stage. -/
def arithmetic (backend : UniformCompilerTemplate.WordBackend) : Word → Word :=
  fun z => UniformFractionTemplate.compileInstruction backend preparedOpcode (prepare z)

theorem arithmetic_mem_FP (backend : UniformCompilerTemplate.WordBackend) : arithmetic backend ∈ FP :=
  mem_FP_comp prepare_mem_FP
    (UniformFractionTemplate.compileInstruction_mem_FP backend preparedOpcode_unary)

/-- Exact immutable metadata, before selecting a particular instruction. -/
def metadataValues (z : Word) : List ℕ :=
  [bitWidth z, if opcode z = literalTag then scalar z 1 else callReply z,
    scalar z 2, scalar z 3] ++
  (List.range (3 * registerStride z)).map
    (fun j => operandField z (j / registerStride z) (j % registerStride z)) ++ [opcode z]

theorem prepare_eq (z : Word) : prepare z =
    pair (graph z) (UniformNatTable.encode (width (graph z)) (metadataValues z)) := by
  unfold prepare
  apply congrArg (pair (graph z))
  apply UniformNatTable.produce_eq_encode
  · simp [metadataValues]; omega
  · intro i hi
    simp only [field, pairFst_pair, pairSnd_pair, List.length_replicate]
    by_cases h0 : i = 0
    · subst i; simp [metadataValues]
    by_cases h1 : i = 1
    · subst i; simp [metadataValues]
    by_cases h2 : i = 2
    · subst i; simp [metadataValues]
    by_cases h3 : i = 3
    · subst i; simp [metadataValues]
    by_cases hOperand : i < 4 + 3 * registerStride z
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 4 := ⟨i - 4, by omega⟩
      have hj : j < 3 * registerStride z := by omega
      simp only [h0, h1, h2, h3, hOperand, ite_false, ite_true, Nat.add_sub_cancel,
        metadataValues, List.getD, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map,
        List.getElem?_range hj]
      rfl
    · have hiLast : i = 4 + 3 * registerStride z := by omega
      subst i
      simp only [h0, h1, h2, h3, hOperand, ite_false, metadataValues, List.getD]
      rw [Nat.add_comm 4]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp)]
      simp

end FairDivision.Optimization.UniformRationalInstructionFrame
