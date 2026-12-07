import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInput
import ArithmeticPrograms.Rational.UniformRationalExpressionBuilders
import ArithmeticPrograms.WordPrograms.UniformNatTableProduction

/-!
# A fixed-template uniform compiler for the literal field source

Templates have finite syntax independent of the EOL dimension. Only the
explicit bounded folds and pointer-argument collections range over source
coordinates. The environment is the original retained source paired with a
unary table of bound indices. Binder registers are explicit; the field
construction allocates a fresh register at each nested coordinate fold.
Every template has an actual all-word FP compiler by structural induction.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open Complexity Complexity.Tactic.PolyTime
open UniformRationalProgramTable
open scoped BigOperators

abbrev Word := List Bool

def root (z : Word) : Word := pairFst z
def «variables» (z : Word) : Word := pairSnd z

def initial (source : Word) : Word := pair source (UniformNatTable.encode 1 [])

def setVarValue (register : ℕ) (value : Word → ℕ) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  if i = register then value z else UniformNatTable.slot («variables» z) i

def setVar (register : ℕ) (value : Word → ℕ) (z : Word) : Word :=
  pair (root z) (UniformNatTable.produce
    (fun z => UniformNatTable.width («variables» z) + value z + register + 1)
    (fun z => max (UniformNatTable.count («variables» z)) (register + 1))
    (setVarValue register value) z)

@[polytime] theorem root_mem_FP : root ∈ FP := Cobham.fstBlock_mem_FP
@[polytime] theorem variables_mem_FP : «variables» ∈ FP := Cobham.sndBlock_mem_FP
@[polytime] theorem initial_mem_FP : initial ∈ FP := by
  have hConst : (fun _ : Word => UniformNatTable.encode 1 []) ∈ FP := constFn_mem_FP _
  exact mem_FP_pair id_mem_FP hConst

@[polytime] theorem setVar_mem_FP (register : ℕ) {value : Word → ℕ} (hv : UnaryFn value) :
    setVar register value ∈ FP := by
  have hSlot : UnaryFn (fun u => UniformNatTable.slot («variables» (pairFst u)) (pairSnd u).length) :=
    UniformRationalProgramTable.slot_comp_unary
      (mem_FP_comp Cobham.fstBlock_mem_FP variables_mem_FP) UnaryFn.index
  have hWidth : UnaryFn (fun z => UniformNatTable.width («variables» z)) :=
    UniformNatTable.width_unary.comp variables_mem_FP
  have hCount : UnaryFn (fun z => UniformNatTable.count («variables» z)) :=
    UniformNatTable.count_unary.comp variables_mem_FP
  have hData : UniformNatTable.produce
      (fun z => UniformNatTable.width («variables» z) + value z + register + 1)
      (fun z => max (UniformNatTable.count («variables» z)) (register + 1))
      (setVarValue register value) ∈ FP := by
    apply UniformNatTable.produce_mem_FP
    · exact ((hWidth.add hv).add (UnaryFn.const register)).add (UnaryFn.const 1)
    · exact hCount.max (UnaryFn.const (register + 1))
    · polytime [setVarValue]
  exact mem_FP_pair root_mem_FP hData

@[simp] theorem root_setVar (register : ℕ) (value : Word → ℕ) (z : Word) :
    root (setVar register value z) = root z := by simp [root, setVar]

/-- Bind the range index carried by the outer pair while retaining its
actual preexisting context. The loop index is read from the outer argument,
not from the context's variable-table payload. -/
def bindValue (register : ℕ) (u : Word) : ℕ :=
  let outer := pairFst u
  let context := pairFst outer
  let i := (pairSnd u).length
  if i = register then (pairSnd outer).length
  else UniformNatTable.slot («variables» context) i

def bind (register : ℕ) (u : Word) : Word :=
  let context := pairFst u
  pair (root context) (UniformNatTable.produce
    (fun w => UniformNatTable.width («variables» (pairFst w)) + (pairSnd w).length + register + 1)
    (fun w => max (UniformNatTable.count («variables» (pairFst w))) (register + 1))
    (bindValue register) u)

@[polytime] theorem bind_mem_FP (register : ℕ) : bind register ∈ FP := by
  have hSlot : UnaryFn (fun u => UniformNatTable.slot
      («variables» (pairFst (pairFst u))) (pairSnd u).length) :=
    UniformRationalProgramTable.slot_comp_unary
      (mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP) variables_mem_FP)
      UnaryFn.index
  have hContext : (fun z => «variables» (pairFst z)) ∈ FP :=
    mem_FP_comp Cobham.fstBlock_mem_FP variables_mem_FP
  have hWidth : UnaryFn (fun z => UniformNatTable.width («variables» (pairFst z))) :=
    UniformNatTable.width_unary.comp hContext
  have hCount : UnaryFn (fun z => UniformNatTable.count («variables» (pairFst z))) :=
    UniformNatTable.count_unary.comp hContext
  have hData : UniformNatTable.produce
      (fun w => UniformNatTable.width («variables» (pairFst w)) + (pairSnd w).length + register + 1)
      (fun w => max (UniformNatTable.count («variables» (pairFst w))) (register + 1))
      (bindValue register) ∈ FP := by
    apply UniformNatTable.produce_mem_FP
    · exact ((hWidth.add UnaryFn.index).add (UnaryFn.const register)).add (UnaryFn.const 1)
    · exact hCount.max (UnaryFn.const (register + 1))
    · polytime [bindValue]
  exact mem_FP_pair (mem_FP_comp Cobham.fstBlock_mem_FP root_mem_FP) hData

@[simp] theorem root_bind (register : ℕ) (z : Word) (i : ℕ) :
    root (bind register (pair z (List.replicate i true))) = root z := by
  simp [root, bind]

theorem variable_bind (register j : ℕ) (z : Word) (i : ℕ)
    (hj : j < max (UniformNatTable.count («variables» z)) (register + 1)) :
    UniformNatTable.slot («variables» (bind register (pair z (List.replicate i true)))) j =
      if j = register then i else UniformNatTable.slot («variables» z) j := by
  have h := UniformNatTable.produce_slot
    (fun w => UniformNatTable.width («variables» (pairFst w)) + (pairSnd w).length + register + 1)
    (fun w => max (UniformNatTable.count («variables» (pairFst w))) (register + 1))
    (bindValue register) (pair z (List.replicate i true)) j (by simpa using hj) ?_
  · simpa [«variables», bind, bindValue] using h
  · simp only [bindValue, pairFst_pair, pairSnd_pair, List.length_replicate]
    split
    · omega
    · have hSlot := UniformNatTable.slot_le_width («variables» z) j
      omega

@[simp] theorem variable_bind_self (register : ℕ) (z : Word) (i : ℕ) :
    UniformNatTable.slot («variables» (bind register (pair z (List.replicate i true)))) register = i := by
  rw [variable_bind register register z i (by omega)]
  simp

inductive Index where
  | literal (n : ℕ)
  | bits
  | successorGates
  | predecessorGates
  | «variable» (register : ℕ)
  | add (left right : Index)
  | sub (left right : Index)
  | mul (left right : Index)
  | div (left right : Index)
  | mod (left right : Index)
  deriving Repr

namespace Index

def eval : Index → Word → ℕ
  | .literal n, _ => n
  | .bits, z => UniformInput.bits (root z)
  | .successorGates, z => UniformInput.successorGates (root z)
  | .predecessorGates, z => UniformInput.predecessorGates (root z)
  | .variable register, z => UniformNatTable.slot («variables» z) register
  | .add a b, z => a.eval z + b.eval z
  | .sub a b, z => a.eval z - b.eval z
  | .mul a b, z => a.eval z * b.eval z
  | .div a b, z => a.eval z / b.eval z
  | .mod a b, z => a.eval z % b.eval z

@[polytime] theorem eval_unary (e : Index) : UnaryFn e.eval := by
  induction e with
  | literal n => exact UnaryFn.const n
  | bits => exact UniformInput.bits_unary.comp root_mem_FP
  | successorGates => exact UniformInput.successorGates_unary.comp root_mem_FP
  | predecessorGates => exact UniformInput.predecessorGates_unary.comp root_mem_FP
  | «variable» k => exact UniformRationalProgramTable.slot_comp_unary variables_mem_FP (UnaryFn.const k)
  | add a b ha hb => simpa only [eval] using ha.add hb
  | sub a b ha hb => simpa only [eval] using ha.sub hb
  | mul a b ha hb => simpa only [eval] using ha.mul hb
  | div a b ha hb => simpa only [eval] using ha.div hb
  | mod a b ha hb => simpa only [eval] using ha.mod hb

end Index

inductive Test where
  | equal (a b : Index)
  | less (a b : Index)
  | leq (a b : Index)
  | and (a b : Test)
  | or (a b : Test)
  | not (a : Test)
  deriving Repr

namespace Test

def eval : Test → Word → Prop
  | .equal a b, z => a.eval z = b.eval z
  | .less a b, z => a.eval z < b.eval z
  | .leq a b, z => a.eval z ≤ b.eval z
  | .and a b, z => a.eval z ∧ b.eval z
  | .or a b, z => a.eval z ∨ b.eval z
  | .not a, z => ¬ a.eval z

instance instDecidableEval (t : Test) (z : Word) : Decidable (t.eval z) :=
  match t with
  | .equal a b => inferInstanceAs (Decidable (a.eval z = b.eval z))
  | .less a b => inferInstanceAs (Decidable (a.eval z < b.eval z))
  | .leq a b => inferInstanceAs (Decidable (a.eval z ≤ b.eval z))
  | .and a b =>
      letI : Decidable (a.eval z) := instDecidableEval a z
      letI : Decidable (b.eval z) := instDecidableEval b z
      inferInstanceAs (Decidable (a.eval z ∧ b.eval z))
  | .or a b =>
      letI : Decidable (a.eval z) := instDecidableEval a z
      letI : Decidable (b.eval z) := instDecidableEval b z
      inferInstanceAs (Decidable (a.eval z ∨ b.eval z))
  | .not a =>
      letI : Decidable (a.eval z) := instDecidableEval a z
      inferInstanceAs (Decidable (¬ a.eval z))
termination_by structural t

@[polytime] theorem eval_polytime (t : Test) : FPPred t.eval := by
  induction t with
  | equal a b => exact FPPred.eq a.eval_unary b.eval_unary
  | less a b => exact FPPred.lt a.eval_unary b.eval_unary
  | leq a b => exact FPPred.le a.eval_unary b.eval_unary
  | and a b ha hb => exact ha.and hb
  | or a b ha hb => exact ha.or hb
  | not a ha => exact ha.not

end Test

inductive Binary where
  | add | sub | mul | div | maximum | minimum | leq | less | equal
  deriving Repr, DecidableEq

def Binary.opcode : Binary → ℕ
  | .add => addTag | .sub => subTag | .mul => mulTag | .div => divTag
  | .maximum => maximumTag | .minimum => minimumTag
  | .leq => leqTag | .less => lessTag | .equal => equalTag

inductive Term where
  | literal (q : ℚ)
  | natural (index : Index)
  | sourceBit (index : Index)
  | coordinate (index : Index)
  | binary (op : Binary) (left right : Term)
  | negate (arg : Term)
  | select (condition left right : Term)
  | ifIndex (condition : Test) (left right : Term)
  | pointer (predecessor : Bool) (output : Index) (register : ℕ) (body : Term)
  | fold (op : Binary) (seed : ℚ) (count : Index) (register : ℕ) (body : Term)
  | andFold (count : Index) (register : ℕ) (body : Term)
  deriving Repr

namespace Term

def inputCount (z : Word) : ℕ := UniformInput.dimension (root z)
def arity (z : Word) : ℕ := UniformInput.bits (root z)

@[polytime] theorem inputCount_unary : UnaryFn inputCount := UniformInput.dimension_unary.comp root_mem_FP
@[polytime] theorem arity_unary : UnaryFn arity := UniformInput.bits_unary.comp root_mem_FP

/-- The literal actual compiler. Its recursion follows the fixed template,
while each explicit coordinate binder uses the imported bounded-range code. -/
def compile : Term → Word → Word
  | .literal q => UniformRationalPostorder.literal inputCount arity
      (fun _ => if q.num < 0 then 1 else 0) (fun _ => q.num.natAbs) (fun _ => q.den)
  | .natural e => UniformRationalPostorder.literal inputCount arity (fun _ => 0) e.eval (fun _ => 1)
  | .sourceBit e => UniformRationalPostorder.literal inputCount arity (fun _ => 0)
      (fun z => UniformInput.sourceBit (root z) (e.eval z)) (fun _ => 1)
  | .coordinate e => UniformRationalPostorder.coordinate inputCount arity e.eval
  | .binary op a b => UniformRationalExpressionBuilders.binary inputCount arity op.opcode a.compile b.compile
  | .negate a => UniformRationalExpressionBuilders.unary negateTag a.compile
  | .select c a b => UniformRationalExpressionBuilders.select inputCount arity c.compile a.compile b.compile
  | .ifIndex test a b => fun z => if test.eval z then a.compile z else b.compile z
  | .pointer pred output register body =>
      let args := fun u => body.compile (bind register u)
      UniformRationalExpressionBuilders.pointer inputCount arity arity
        (fun _ => if pred then 1 else 0) output.eval
        (fun z => if pred then UniformInput.predecessorGates (root z)
          else UniformInput.successorGates (root z)) args
  | .fold op q count register body =>
      let args := fun u => body.compile (bind register u)
      UniformRationalExpressionBuilders.fold inputCount arity count.eval op.opcode q args
  | .andFold count register body =>
      let args := fun u => body.compile (bind register u)
      UniformRationalExpressionBuilders.andFold inputCount arity count.eval args

/-- No externally supplied evaluator certificate occurs in this theorem. -/
@[polytime] theorem compile_mem_FP (t : Term) : t.compile ∈ FP := by
  induction t with
  | literal q =>
      simpa only [compile] using
        (UniformRationalPostorder.literal_mem_FP inputCount_unary arity_unary
          (UnaryFn.const (if q.num < 0 then 1 else 0))
          (UnaryFn.const q.num.natAbs) (UnaryFn.const q.den))
  | natural e =>
      simpa only [compile] using
        (UniformRationalPostorder.literal_mem_FP inputCount_unary arity_unary
          (UnaryFn.const 0) e.eval_unary (UnaryFn.const 1))
  | sourceBit e =>
      simpa only [compile] using
        (UniformRationalPostorder.literal_mem_FP inputCount_unary arity_unary
          (UnaryFn.const 0) (UniformInput.sourceBit_unary root_mem_FP e.eval_unary)
          (UnaryFn.const 1))
  | coordinate e =>
      simpa only [compile] using
        (UniformRationalPostorder.coordinate_mem_FP inputCount_unary arity_unary e.eval_unary)
  | binary op a b ha hb =>
      simpa only [compile] using
        (UniformRationalExpressionBuilders.binary_mem_FP op.opcode inputCount_unary arity_unary ha hb)
  | negate a ha =>
      simpa only [compile] using
        (UniformRationalExpressionBuilders.unary_mem_FP negateTag ha)
  | select c a b hc ha hb =>
      simpa only [compile] using
        (UniformRationalExpressionBuilders.select_mem_FP inputCount_unary arity_unary hc ha hb)
  | ifIndex test a b ha hb =>
      simpa only [compile] using (FPPred.ite_mem_FP test.eval_polytime ha hb)
  | pointer pred output register body ih =>
      have hArgs : (fun u => body.compile (bind register u)) ∈ FP :=
        mem_FP_comp (bind_mem_FP register) ih
      have hGates : UnaryFn (fun z => if pred then UniformInput.predecessorGates (root z)
          else UniformInput.successorGates (root z)) := by
        cases pred <;> simp only [Bool.false_eq_true, if_false, if_true]
        · exact UniformInput.successorGates_unary.comp root_mem_FP
        · exact UniformInput.predecessorGates_unary.comp root_mem_FP
      simpa only [compile] using
        (UniformRationalExpressionBuilders.pointer_mem_FP inputCount_unary arity_unary arity_unary
          (UnaryFn.const (if pred then 1 else 0)) output.eval_unary hGates hArgs)
  | fold op q count register body ih =>
      have hArgs : (fun u => body.compile (bind register u)) ∈ FP :=
        mem_FP_comp (bind_mem_FP register) ih
      simpa only [compile] using
        (UniformRationalExpressionBuilders.fold_mem_FP op.opcode q
          inputCount_unary arity_unary count.eval_unary hArgs)
  | andFold count register body ih =>
      have hArgs : (fun u => body.compile (bind register u)) ∈ FP :=
        mem_FP_comp (bind_mem_FP register) ih
      simpa only [compile] using
        (UniformRationalExpressionBuilders.andFold_mem_FP
          inputCount_unary arity_unary count.eval_unary hArgs)

end Term

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
