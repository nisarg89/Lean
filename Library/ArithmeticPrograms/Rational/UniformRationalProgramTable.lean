import ArithmeticPrograms.WordPrograms.UniformNatTable
import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgram

/-!
# Uniform fixed-record serialization of rational Programs

Header fields are `[inputs,maxArity,cells,outputs]`, followed by all output
references and then `cells` rows of width `11+maxArity`. Row scalar fields
0..10 are `[opcode,sign,num,den,coordOrLeft,right,condition,arity,gates,
pointerTag,pointerOutput]`; the remaining fields hold actual argument refs.
Pointer tags 0 and 1 designate the retained successor and predecessor gate
tables. The output index is retained because a rational instruction calls a
particular output-restricted pointer circuit. Every unused field is zero.

The internal fields are unary, with polynomial width rulers. These are
actual machine-based FP table readers and producers via Complexitylib.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalProgramTable

open Complexity Complexity.Tactic.PolyTime
open RationalCircuitProgram
open FairDivision.FE

abbrev Word := List Bool

/-- The syntax tags are fixed throughout the field-program release. -/
def literalTag : ℕ := 0
def coordinateTag : ℕ := 1
def addTag : ℕ := 2
def subTag : ℕ := 3
def mulTag : ℕ := 4
def divTag : ℕ := 5
def negateTag : ℕ := 6
def maximumTag : ℕ := 7
def minimumTag : ℕ := 8
def leqTag : ℕ := 9
def lessTag : ℕ := 10
def equalTag : ℕ := 11
def selectTag : ℕ := 12
def pointerTag : ℕ := 13

structure Record where
  opcode : ℕ
  sign : ℕ := 0
  numerator : ℕ := 0
  denominator : ℕ := 0
  left : ℕ := 0
  right : ℕ := 0
  condition : ℕ := 0
  arity : ℕ := 0
  gates : ℕ := 0
  pointer : ℕ := 0
  pointerOutput : ℕ := 0
  arguments : List ℕ := []
  deriving DecidableEq, Repr

def Record.scalar (r : Record) (i : ℕ) : ℕ :=
  match i with
  | 0 => r.opcode
  | 1 => r.sign
  | 2 => r.numerator
  | 3 => r.denominator
  | 4 => r.left
  | 5 => r.right
  | 6 => r.condition
  | 7 => r.arity
  | 8 => r.gates
  | 9 => r.pointer
  | 10 => r.pointerOutput
  | _ => 0

def Record.field (A : ℕ) (r : Record) (i : ℕ) : ℕ :=
  if i < 11 then r.scalar i else if i < 11 + A then r.arguments.getD (i - 11) 0 else 0

def Record.fields (A : ℕ) (r : Record) : List ℕ := (List.range (11 + A)).map (r.field A)

@[simp] theorem Record.fields_length (A : ℕ) (r : Record) : (r.fields A).length = 11 + A := by
  simp [fields]

@[simp] theorem Record.fields_getD (A : ℕ) (r : Record) (i : ℕ) (hi : i < 11 + A) :
    (r.fields A).getD i 0 = r.field A i := by simp [fields, List.getD_map, hi]

def Record.literal (q : ℚ) : Record :=
  { opcode := literalTag, sign := if q.num < 0 then 1 else 0,
    numerator := q.num.natAbs, denominator := q.den }

def Record.coordinate (j : ℕ) : Record := { opcode := coordinateTag, left := j }
def Record.unary (opcode a : ℕ) : Record := { opcode := opcode, left := a }
def Record.binary (opcode a b : ℕ) : Record := { opcode := opcode, left := a, right := b }
def Record.select (c a b : ℕ) : Record :=
  { opcode := selectTag, left := a, right := b, condition := c }
def Record.pointerCall (tag output gates : ℕ) (args : List ℕ) : Record :=
  { opcode := pointerTag, arity := args.length, gates := gates,
    pointer := tag, pointerOutput := output, arguments := args }

/-- Exactly the scalar positions that are cell references for a given tag.
Coordinate indices and literal fields are not relocated. -/
def isReferenceField (opcode i : ℕ) : Prop :=
  (i = 4 ∧ 2 ≤ opcode ∧ opcode ≤ 12) ∨
  (i = 5 ∧ 2 ≤ opcode ∧ opcode ≤ 12 ∧ opcode ≠ 6) ∨
  (i = 6 ∧ opcode = 12) ∨ (11 ≤ i ∧ opcode = 13)

instance (opcode i : ℕ) : Decidable (isReferenceField opcode i) := by
  unfold isReferenceField
  infer_instance

def relocateField (offset opcode i value : ℕ) : ℕ :=
  if isReferenceField opcode i then value + offset else value

def Record.relocate (offset : ℕ) (r : Record) : Record :=
  { r with
    left := relocateField offset r.opcode 4 r.left
    right := relocateField offset r.opcode 5 r.right
    condition := relocateField offset r.opcode 6 r.condition
    arguments := if r.opcode = pointerTag then r.arguments.map (· + offset) else r.arguments }

theorem Record.field_relocate (A offset : ℕ) (r : Record) (i : ℕ) (hi : i < 11 + A)
    (hArgs : r.opcode = pointerTag → A = r.arguments.length) :
    (r.relocate offset).field A i = relocateField offset r.opcode i (r.field A i) := by
  by_cases h : i < 11
  · interval_cases i <;> simp [field, scalar, relocate, relocateField, isReferenceField,
      literalTag, coordinateTag, addTag, subTag, mulTag, divTag, negateTag,
      maximumTag, minimumTag, leqTag, lessTag, equalTag, selectTag, pointerTag]
  · have hIndex : i - 11 < A := by omega
    have hLarge : 11 ≤ i := by omega
    have hFour : i ≠ 4 := by omega
    have hFive : i ≠ 5 := by omega
    have hSix : i ≠ 6 := by omega
    have hRef : isReferenceField r.opcode i ↔ r.opcode = pointerTag := by
      simp [isReferenceField, hFour, hFive, hSix, hLarge, pointerTag]
    by_cases hp : r.opcode = pointerTag
    · have hLen := hArgs hp
      have hArgIndex : i - 11 < r.arguments.length := by omega
      have hMapIndex :
          i - 11 < (r.arguments.map (· + offset)).length := by
        simpa only [List.length_map] using hArgIndex
      have hArgsGet :
          (r.arguments.map (· + offset)).getD (i - 11) 0 =
            r.arguments.getD (i - 11) 0 + offset := by
        rw [List.getD_eq_getElem _ _ hMapIndex,
          List.getD_eq_getElem _ _ hArgIndex, List.getElem_map]
      have hRelocate :
          relocateField offset r.opcode i (r.field A i) =
            r.field A i + offset := by
        unfold relocateField
        exact if_pos (hRef.mpr hp)
      rw [hRelocate]
      simpa only [field, h, hi, if_false, if_true, relocate,
        if_pos hp] using hArgsGet
    · have hRelocate :
          relocateField offset r.opcode i (r.field A i) =
            r.field A i := by
        unfold relocateField
        exact if_neg (mt hRef.mp hp)
      rw [hRelocate]
      simp only [field, h, hi, if_false, if_true, relocate, if_neg hp]

/-- Literal flat values of one actual instruction table. -/
def values (inputs A : ℕ) (outputs : List ℕ) (code : List Record) : List ℕ :=
  [inputs, A, code.length, outputs.length] ++ outputs ++ code.flatMap (Record.fields A)

def encode (W inputs A : ℕ) (outputs : List ℕ) (code : List Record) : Word :=
  UniformNatTable.encode W (values inputs A outputs code)

def inputs (z : Word) : ℕ := UniformNatTable.slot z 0
def maxArity (z : Word) : ℕ := UniformNatTable.slot z 1
def cells (z : Word) : ℕ := UniformNatTable.slot z 2
def outputs (z : Word) : ℕ := UniformNatTable.slot z 3
def rowWidth (z : Word) : ℕ := 11 + maxArity z
def outputRef (z : Word) (i : ℕ) : ℕ := UniformNatTable.slot z (4 + i)
def recordField (z : Word) (row field : ℕ) : ℕ :=
  UniformNatTable.slot z (4 + outputs z + rowWidth z * row + field)

/-- Slot access after an arbitrary actual FP source computation and with an
arbitrary actual unary-time index. This is the bounded range theorem, not an
assumption that an arbitrary table lookup takes unit time. -/
theorem slot_comp_unary {source : Word → Word} {index : Word → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn index) :
    UnaryFn (fun z => UniformNatTable.slot (source z) (index z)) := by
  have hW : UnaryFn (fun z => UniformNatTable.width (source z)) :=
    UniformNatTable.width_unary.comp hs
  have hPayload : (fun z => UniformNatTable.payload (source z)) ∈ FP :=
    mem_FP_comp hs UniformNatTable.payload_mem_FP
  have hPos : UnaryFn (fun u => UniformNatTable.width (source (pairFst u)) * index (pairFst u) +
      (pairSnd u).length) := (hW.lift.mul hi.lift).add UnaryFn.index
  have hBit := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hPayload) hPos
  have hTerm : UnaryFn (fun u => if (UniformNatTable.payload (source (pairFst u))).getD
      (UniformNatTable.width (source (pairFst u)) * index (pairFst u) + (pairSnd u).length) false
      then 1 else 0) := by
    simpa using UnaryFn.ite hBit (UnaryFn.const 1) (UnaryFn.const 0)
  exact (hW.sum hTerm).of_eq (fun z => by
    simp only [UniformNatTable.slot, pairFst_pair, pairSnd_pair, List.length_replicate])

@[polytime] theorem inputs_unary : UnaryFn inputs := UniformNatTable.slot_unary (UnaryFn.const 0)
@[polytime] theorem maxArity_unary : UnaryFn maxArity := UniformNatTable.slot_unary (UnaryFn.const 1)
@[polytime] theorem cells_unary : UnaryFn cells := UniformNatTable.slot_unary (UnaryFn.const 2)
@[polytime] theorem outputs_unary : UnaryFn outputs := UniformNatTable.slot_unary (UnaryFn.const 3)
@[polytime] theorem rowWidth_unary : UnaryFn rowWidth := by polytime [rowWidth]

@[polytime] theorem outputRef_unary {source : Word → Word} {index : Word → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn index) : UnaryFn (fun z => outputRef (source z) (index z)) := by
  apply slot_comp_unary hs
  polytime

@[polytime] theorem recordField_unary {source : Word → Word} {row field : Word → ℕ}
    (hs : source ∈ FP) (hr : UnaryFn row) (hf : UnaryFn field) :
    UnaryFn (fun z => recordField (source z) (row z) (field z)) := by
  apply slot_comp_unary hs
  polytime

@[polytime] theorem referenceField_polytime {opcode field : Word → ℕ}
    (ho : UnaryFn opcode) (hf : UnaryFn field) :
    FPPred (fun z => isReferenceField (opcode z) (field z)) := by
  polytime [isReferenceField]

@[polytime] theorem relocateField_unary {offset opcode field value : Word → ℕ}
    (hOffset : UnaryFn offset) (hOpcode : UnaryFn opcode) (hField : UnaryFn field)
    (hValue : UnaryFn value) :
    UnaryFn (fun z => relocateField (offset z) (opcode z) (field z) (value z)) := by
  have hRef := referenceField_polytime hOpcode hField
  exact UnaryFn.ite hRef (hValue.add hOffset) hValue

def Fits (W inputs A : ℕ) (out : List ℕ) (code : List Record) : Prop :=
  ∀ v ∈ values inputs A out code, v ≤ W

theorem values_length (inputs A : ℕ) (out : List ℕ) (code : List Record) :
    (values inputs A out code).length = 4 + out.length + (11 + A) * code.length := by
  induction code with
  | nil => simp [values] <;> omega
  | cons r code ih =>
      simp [values, List.flatMap_cons, Nat.mul_succ, Nat.add_assoc] at *
      omega

theorem slot_encode_exact (W inputs A : ℕ) (out : List ℕ) (code : List Record)
    (hFits : Fits W inputs A out code) (i : ℕ) (hi : i < (values inputs A out code).length) :
    UniformNatTable.slot (encode W inputs A out code) i = (values inputs A out code).getD i 0 := by
  rw [encode, UniformNatTable.slot_encode W _ i hi]
  apply min_eq_left
  apply hFits
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem inputs_encode (W n A : ℕ) (out : List ℕ) (code : List Record)
    (hFits : Fits W n A out code) : inputs (encode W n A out code) = n := by
  simpa [inputs, values] using slot_encode_exact W n A out code hFits 0 (by simp [values])

theorem maxArity_encode (W n A : ℕ) (out : List ℕ) (code : List Record)
    (hFits : Fits W n A out code) : maxArity (encode W n A out code) = A := by
  simpa [maxArity, values] using slot_encode_exact W n A out code hFits 1 (by simp [values])

theorem cells_encode (W n A : ℕ) (out : List ℕ) (code : List Record)
    (hFits : Fits W n A out code) : cells (encode W n A out code) = code.length := by
  simpa [cells, values] using slot_encode_exact W n A out code hFits 2 (by simp [values])

theorem outputs_encode (W n A : ℕ) (out : List ℕ) (code : List Record)
    (hFits : Fits W n A out code) : outputs (encode W n A out code) = out.length := by
  simpa [outputs, values] using slot_encode_exact W n A out code hFits 3 (by simp [values])

end FairDivision.Optimization.UniformRationalProgramTable
