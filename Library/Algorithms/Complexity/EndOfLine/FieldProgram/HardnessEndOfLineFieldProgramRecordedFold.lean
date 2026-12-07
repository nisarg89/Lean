import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformAtomic
import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilderIdentity
import Mathlib.Data.List.OfFn

/-!
# Constructive recorded postorder of a finite arithmetic fold

The literal record list is the concatenation of all child code, one seed
literal, and reverse-order operation records. The proof constructs the actual
shared Program recording, then identifies its code list and last output.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate

open FairDivision.Optimization
open RationalCircuitProgram UniformRationalProgramTable
open FairDivision.FE

variable {N gs gp inputs : ℕ}

@[simp] theorem Record.relocate_relocate (r : Record) (a b : ℕ) :
    (r.relocate a).relocate b = r.relocate (a + b) := by
  cases r
  simp only [Record.relocate, relocateField]
  split_ifs <;> simp [List.map_map, Function.comp_def, Nat.add_assoc]

@[simp] theorem Record.relocate_literal (q : ℚ) (offset : ℕ) :
    (Record.literal q).relocate offset = Record.literal q := by
  simp [Record.literal, Record.relocate, relocateField, isReferenceField, literalTag, pointerTag]

@[simp] theorem Record.relocate_binary (op : Binary) (a b offset : ℕ) :
    (Record.binary op.opcode a b).relocate offset = Record.binary op.opcode (a + offset) (b + offset) := by
  cases op <;> simp [Record.binary, Record.relocate, relocateField, isReferenceField, Binary.opcode,
    addTag, subTag, mulTag, divTag, maximumTag, minimumTag, leqTag, lessTag, equalTag, pointerTag]

structure Recorded (C : EOLCircuitPair N gs gp) (inputs : ℕ) where
  expression : Expression inputs
  recording : Recording C expression.compile

namespace Recorded

variable (C : EOLCircuitPair N gs gp)

def cells (a : Recorded C inputs) : ℕ := a.expression.compile.cells
def output (a : Recorded C inputs) : ℕ := (a.expression.compile.program.output 0).val
def code (a : Recorded C inputs) : List Record := List.ofFn a.recording.code

def literal (q : ℚ) : Recorded C inputs :=
  ⟨.literal q, PointerExpression.recording C (.literal q)⟩

def binary (op : Binary) (a b : Recorded C inputs) : Recorded C inputs where
  expression := op.expression a.expression b.expression
  recording := by
    let p := a.expression.compile.parallel b.expression.compile
    let inst : Op inputs p.cells := op.instruction (p.program.output 0) (p.program.output 1)
    let record := Record.binary op.opcode (p.program.output 0).val (p.program.output 1).val
    let sidecar := (a.recording.parallel C b.recording).emit C inst record (op.«matches» C _ _)
    cases op <;> exact sidecar

@[simp] theorem code_length (a : Recorded C inputs) : (a.code C).length = a.cells C := by simp [code, cells]
@[simp] theorem cells_literal (q : ℚ) : (literal C (inputs := inputs) q).cells C = 1 := rfl
@[simp] theorem output_literal (q : ℚ) : (literal C (inputs := inputs) q).output C = 0 := rfl

theorem code_emit {out : ℕ} {p : Fragment inputs out} (r : Recording C p)
    (op : Op inputs p.cells) (record : Record) (h : InstructionMatches C record op) :
    List.ofFn (r.emit C op record h).code = List.ofFn r.code ++ [record] := by
  change List.ofFn (fun i : Fin (p.cells + 1) =>
    Fin.lastCases (motive := fun _ => Record) (record.relocate 0)
      (fun j => (r.code j).relocate 0) i) = _
  rw [List.ofFn_succ_last]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Record.relocate_zero]

theorem code_parallel {out₁ out₂ : ℕ}
    {p : Fragment inputs out₁} {q : Fragment inputs out₂}
    (r : Recording C p) (s : Recording C q) :
    List.ofFn (r.parallel C s).code = List.ofFn r.code ++ (List.ofFn s.code).map (Record.relocate p.cells) := by
  change List.ofFn (fun i : Fin (p.cells + q.cells) =>
    Fin.addCases (motive := fun _ => Record) (fun j => (r.code j).relocate 0)
      (fun j => (s.code j).relocate p.cells) i) = _
  rw [List.ofFn_add]
  simp only [show ∀ i : Fin p.cells, i.castLE (Nat.le_add_right p.cells q.cells) = i.castAdd q.cells
      from fun _ => rfl, Fin.addCases_left, Fin.addCases_right, Record.relocate_zero, List.map_ofFn,
      Function.comp_def]

@[simp] theorem code_literal (q : ℚ) : (literal C (inputs := inputs) q).code C = [Record.literal q] := by
  rfl

@[simp] theorem cells_binary (op : Binary) (a b : Recorded C inputs) :
    (binary C op a b).cells C = a.cells C + b.cells C + 1 := by
  change (op.expression a.expression b.expression).compile.cells = _
  cases op <;> rfl

@[simp] theorem output_binary (op : Binary) (a b : Recorded C inputs) :
    (binary C op a b).output C = a.cells C + b.cells C := by
  change ((op.expression a.expression b.expression).compile.program.output 0).val = _
  cases op <;> rfl

@[simp] theorem code_binary (op : Binary) (a b : Recorded C inputs) :
    (binary C op a b).code C = a.code C ++ (b.code C).map (Record.relocate (a.cells C)) ++
      [Record.binary op.opcode (a.output C) (b.output C + a.cells C)] := by
  let p := a.expression.compile.parallel b.expression.compile
  have hLeft : (p.program.output 0).val = a.output C := rfl
  have hRight : (p.program.output 1).val = a.cells C + b.output C := rfl
  let inst : Op inputs p.cells := op.instruction (p.program.output 0) (p.program.output 1)
  let last := Record.binary op.opcode (p.program.output 0).val (p.program.output 1).val
  have hCode := code_emit C (a.recording.parallel C b.recording) inst last (op.«matches» C _ _)
  have hParallel := code_parallel C a.recording b.recording
  have hResult := hCode.trans (congrArg (· ++ [last]) hParallel)
  rw [Nat.add_comm (b.output C) (a.cells C), ← hLeft, ← hRight]
  cases op <;> exact hResult

/-- Concatenate child records in source order, shifting every actual cell ref. -/
def inputCode : List (Recorded C inputs) → List Record
  | [] => []
  | a :: xs => a.code C ++ (inputCode xs).map (Record.relocate (a.cells C))

def inputRefs : List (Recorded C inputs) → List ℕ
  | [] => []
  | a :: xs => a.output C :: (inputRefs xs).map (· + a.cells C)

def inputCells (xs : List (Recorded C inputs)) : ℕ := (xs.map (Recorded.cells C)).sum

@[simp] theorem inputCells_nil : inputCells C ([] : List (Recorded C inputs)) = 0 := rfl
@[simp] theorem inputCells_cons (a : Recorded C inputs) (xs : List (Recorded C inputs)) :
    inputCells C (a :: xs) = a.cells C + inputCells C xs := rfl
@[simp] theorem inputRefs_length (xs : List (Recorded C inputs)) : (inputRefs C xs).length = xs.length := by
  induction xs <;> simp [inputRefs, *]
@[simp] theorem inputCode_length (xs : List (Recorded C inputs)) : (inputCode C xs).length = inputCells C xs := by
  induction xs <;> simp [inputCode, inputCells, *]

/-- Reverse-order operation records over the collected child output refs. -/
def tailCode (op : Binary) (seedAddress : ℕ) : List ℕ → List Record
  | [] => []
  | r :: refs => tailCode op seedAddress refs ++ [Record.binary op.opcode r (seedAddress + refs.length)]

theorem tailCode_shift (op : Binary) (seed offset : ℕ) (refs : List ℕ) :
    (tailCode op seed refs).map (Record.relocate offset) =
      tailCode op (seed + offset) (refs.map (· + offset)) := by
  induction refs with
  | nil => rfl
  | cons r refs ih =>
      simp [tailCode, ih, List.map_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem tailCode_length (op : Binary) (seed : ℕ) (refs : List ℕ) :
    (tailCode op seed refs).length = refs.length := by induction refs <;> simp [tailCode, *]

theorem tailCode_getD (op : Binary) (seed : ℕ) (refs : List ℕ) (t : ℕ) (ht : t < refs.length) :
    (tailCode op seed refs).getD t (Record.literal 0) =
      Record.binary op.opcode (refs.getD (refs.length - 1 - t) 0) (seed + t) := by
  induction refs generalizing t with
  | nil => simp at ht
  | cons r refs ih =>
      by_cases hBefore : t < refs.length
      · have hCode : t < (tailCode op seed refs).length := by simpa only [tailCode_length] using hBefore
        rw [tailCode, List.getD_append _ _ _ _ hCode, ih t hBefore]
        have hIndex : (r :: refs).length - 1 - t = (refs.length - 1 - t) + 1 := by
          simp only [List.length_cons]
          omega
        rw [hIndex, List.getD_cons_succ]
      · have htEq : t = refs.length := by simp only [List.length_cons] at ht; omega
        subst t
        rw [tailCode, List.getD_append_right _ _ _ _ (by simp)]
        simp [tailCode_length, List.getD_cons_zero]

/-- The actual recursively constructed shared expression and recording. -/
def fold (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) : Recorded C inputs :=
  xs.foldr (Recorded.binary C op) (Recorded.literal C q)

@[simp] theorem expression_fold (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) :
    (fold C op q xs).expression = (xs.map Recorded.expression).foldr op.expression (.literal q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change op.expression a.expression (fold C op q xs).expression = _
      rw [ih, List.map_cons, List.foldr_cons]

@[simp] theorem cells_fold (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) :
    (fold C op q xs).cells C = inputCells C xs + 1 + xs.length := by
  induction xs with
  | nil => simp [fold]
  | cons a xs ih =>
      change (binary C op a (fold C op q xs)).cells C = _
      rw [cells_binary, ih, inputCells_cons, List.length_cons]
      omega

@[simp] theorem output_fold (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) :
    (fold C op q xs).output C = inputCells C xs + xs.length := by
  cases xs with
  | nil => simp [fold]
  | cons a xs =>
      change (binary C op a (fold C op q xs)).output C = _
      rw [output_binary, cells_fold, inputCells_cons, List.length_cons]
      omega

/-- Every actual record of the literal fold, in physical address order. -/
theorem code_fold (op : Binary) (q : ℚ) (xs : List (Recorded C inputs)) :
    (fold C op q xs).code C = inputCode C xs ++ [Record.literal q] ++
      tailCode op (inputCells C xs) (inputRefs C xs) := by
  induction xs with
  | nil => simp [fold, inputCode, inputCells, inputRefs, tailCode]
  | cons a xs ih =>
      change (binary C op a (fold C op q xs)).code C = _
      simp only [code_binary, ih, List.map_append, List.map_cons,
        List.map_nil, Record.relocate_literal, inputCode, inputCells_cons, inputRefs,
        tailCode, output_fold, inputRefs_length]
      rw [tailCode_shift]
      simp [List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

end Recorded

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformTemplate
