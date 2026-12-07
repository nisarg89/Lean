import ArithmeticPrograms.Rational.UniformFractionCorrectness
import ArithmeticPrograms.Rational.UniformRationalProgramTable

/-!
# Literal shared fraction registers for the uniform program interpreter

A register table stores `[U,count]`, followed by one sign fanin and two
little-endian vectors of length U per register. Updating one cell copies
literal references. Earlier arithmetic syntax is never expanded again.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionRegisters

open Complexity Complexity.Tactic.PolyTime Std.Sat AIGRawBuilder RationalAIGMacros
open UniformNatTable

abbrev Word := List Bool

def bitWidth (z : Word) : ℕ := slot z 0
def count (z : Word) : ℕ := slot z 1
def stride (z : Word) : ℕ := 1 + 2 * bitWidth z
def field (z : Word) (r c : ℕ) : ℕ := slot z (2 + stride z * r + c)

@[polytime] theorem bitWidth_unary : UnaryFn bitWidth := slot_unary (UnaryFn.const 0)
@[polytime] theorem count_unary : UnaryFn count := slot_unary (UnaryFn.const 1)
@[polytime] theorem stride_unary : UnaryFn stride := by polytime [stride]

@[polytime] theorem field_unary {table : Word → Word} {row column : Word → ℕ}
    (ht : table ∈ FP) (hr : UnaryFn row) (hc : UnaryFn column) :
    UnaryFn (fun z => field (table z) (row z) (column z)) := by
  unfold field
  apply slot_computed_unary ht
  polytime

variable {U : ℕ}

def rowFields (r : FractionRegister U) : List ℕ :=
  r.negative.val :: (UniformVectorTable.addresses r.numerator ++ UniformVectorTable.addresses r.denominator)

def fields (rs : List (FractionRegister U)) : List ℕ :=
  [U, rs.length] ++ rs.flatMap rowFields

def encode (W : ℕ) (rs : List (FractionRegister U)) : Word := UniformNatTable.encode W (fields rs)

def Fits (W : ℕ) (rs : List (FractionRegister U)) : Prop := ∀ v ∈ fields rs, v ≤ W

@[simp] theorem rowFields_length (r : FractionRegister U) : (rowFields r).length = 1 + 2 * U := by
  simp [rowFields]; omega

@[simp] theorem fields_length (rs : List (FractionRegister U)) :
    (fields rs).length = 2 + (1 + 2 * U) * rs.length := by
  simp [fields, List.length_flatMap, rowFields_length, Nat.mul_comm]
  omega

/-- Logical register denoted by a literal finite table row. -/
def read (z : Word) (r : ℕ) : FractionRegister U :=
  ⟨.ofRaw (field z r 0), fun i => .ofRaw (field z r (1 + i.val)),
    fun i => .ofRaw (field z r (1 + U + i.val))⟩

theorem flatMap_row_getD (rs : List (FractionRegister U)) (r c : ℕ)
    (hr : r < rs.length) (hc : c < 1 + 2 * U) :
    (rs.flatMap rowFields).getD ((1 + 2 * U) * r + c) 0 =
      (rowFields (rs[r])).getD c 0 := by
  simpa using FixedBlockWordSlices.flatMap_field rs rowFields (1 + 2 * U)
    (fun x _ => rowFields_length x) ⟨r, hr⟩ ⟨c, hc⟩

theorem field_encode (W : ℕ) (rs : List (FractionRegister U)) (hFits : Fits W rs)
    (r c : ℕ) (hr : r < rs.length) (hc : c < 1 + 2 * U) :
    field (encode W rs) r c = (rowFields rs[r]).getD c 0 := by
  have hU : U ≤ W := hFits _ (by simp [fields])
  have hn : rs.length ≤ W := hFits _ (by simp [fields])
  have huRead : bitWidth (encode W rs) = U := by
    simp [bitWidth, encode, fields, UniformNatTable.slot_encode, min_eq_left hU]
  have hi : 2 + (1 + 2 * U) * r + c < (fields rs).length := by
    rw [fields_length]; nlinarith
  have hScalar := UniformNatTable.slot_encode W (fields rs) _ hi
  have hv : (fields rs).getD (2 + (1 + 2 * U) * r + c) 0 ≤ W := by
    apply hFits
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  unfold field stride
  rw [huRead, encode, hScalar, min_eq_left hv]
  unfold fields
  rw [List.getD_append_right _ _ 0 _ (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 2 + (1 + 2 * U) * r + c - 2 = (1 + 2 * U) * r + c by omega]
  exact flatMap_row_getD rs r c hr hc

theorem read_encode (W : ℕ) (rs : List (FractionRegister U)) (hFits : Fits W rs)
    (r : Fin rs.length) : read (encode W rs) r.val = rs[r] := by
  have ext {a b : FractionRegister U} (hs : a.negative = b.negative)
      (hn : a.numerator = b.numerator) (hd : a.denominator = b.denominator) : a = b := by
    cases a
    cases b
    simp_all only
  apply ext
  · simp [read, field_encode W rs hFits r.val 0 r.isLt (by omega), rowFields]
  · funext i
    change AIG.Fanin.ofRaw (field (encode W rs) r.val (1 + i.val)) = rs[r].numerator i
    rw [field_encode W rs hFits _ _ r.isLt (by omega), rowFields,
      Nat.add_comm 1 i.val, List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by simp), UniformVectorTable.addresses_getD]
    rfl
  · funext i
    change AIG.Fanin.ofRaw (field (encode W rs) r.val (1 + U + i.val)) = rs[r].denominator i
    rw [field_encode W rs hFits _ _ r.isLt (by omega), rowFields,
      show 1 + U + i.val = (U + i.val) + 1 by omega, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [UniformVectorTable.addresses_length, Nat.add_sub_cancel_left,
      UniformVectorTable.addresses_getD]
    rfl

/-- Update request: `(oldTable,(unaryRow,newFractionRegister))`. -/
def updateTable (z : Word) : Word := pairFst z
def updateRow (z : Word) : ℕ := (pairFst (pairSnd z)).length
def updateRegister (z : Word) : Word := pairSnd (pairSnd z)

def updateField (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let old := updateTable z
  if i < 2 then slot old i
  else if (i - 2) / stride old = updateRow z then
    slot (updateRegister z) (1 + (i - 2) % stride old)
  else slot old i

def update (z : Word) : Word :=
  UniformNatTable.produce (fun z => width (updateTable z))
    (fun z => 2 + stride (updateTable z) * count (updateTable z)) updateField z

@[polytime] theorem updateField_unary : UnaryFn updateField := by
  unfold updateField updateTable updateRow updateRegister
  polytime

@[polytime] theorem update_mem_FP : update ∈ FP := by
  unfold update
  apply UniformNatTable.produce_mem_FP
  · exact width_unary.comp Cobham.fstBlock_mem_FP
  · polytime [updateTable]
  · exact updateField_unary

/-- A single row replacement is exact, including the unchanged table width. -/
theorem update_encode (W : ℕ) (rs : List (FractionRegister U)) (r : Fin rs.length)
    (value : FractionRegister U) (hFits : Fits W rs)
    (hNew : ∀ v ∈ rowFields value, v ≤ W) :
    update (pair (encode W rs) (pair (List.replicate r.val true)
      (UniformFractionTemplate.registerCode W value))) =
        encode W (rs.set r.val value) := by
  have hU : U ≤ W := hFits _ (by simp [fields])
  have hn : rs.length ≤ W := hFits _ (by simp [fields])
  have hWidth : width (encode W rs) = W := by simp [encode]
  have hBits : bitWidth (encode W rs) = U := by
    simp [bitWidth, encode, fields, UniformNatTable.slot_encode, min_eq_left hU]
  have hCount : count (encode W rs) = rs.length := by
    simp [count, encode, fields, UniformNatTable.slot_encode, min_eq_left hn]
  let q := pair (encode W rs) (pair (List.replicate r.val true)
    (UniformFractionTemplate.registerCode W value))
  have hTableQ : updateTable q = encode W rs := by simp [q, updateTable]
  have hWidthQ : width (updateTable q) = W := by
    simpa only [hTableQ] using hWidth
  change update q = UniformNatTable.encode W (fields (rs.set r.val value))
  unfold update
  conv_rhs => rw [← hWidthQ]
  apply UniformNatTable.produce_eq_encode
  · simp only [fields_length, List.length_set, hTableQ, hBits, hCount, stride]
  · intro i hi
    simp only [updateField, q, updateTable, updateRow, updateRegister,
      pairFst_pair, pairSnd_pair, List.length_replicate, hBits, stride]
    by_cases hHeader : i < 2
    · interval_cases i
      · simpa [hHeader, fields, bitWidth] using hBits
      · simpa [hHeader, fields, count] using hCount
    · let row := (i - 2) / (1 + 2 * U)
      let col := (i - 2) % (1 + 2 * U)
      have hStride : 0 < 1 + 2 * U := by omega
      have hcol : col < 1 + 2 * U := Nat.mod_lt _ hStride
      have hrow : row < rs.length := by
        apply (Nat.div_lt_iff_lt_mul hStride).mpr
        simp only [hTableQ, hBits, hCount, stride] at hi
        rw [Nat.mul_comm rs.length (1 + 2 * U)]
        omega
      have hIndex : i = 2 + (1 + 2 * U) * row + col := by
        dsimp [row, col]
        have hDivision := Nat.mod_add_div (i - 2) (1 + 2 * U)
        omega
      have hrowSet : row < (rs.set r.val value).length := by simpa using hrow
      have hfield :
          (fields (rs.set r.val value)).getD i 0 =
            (rowFields ((rs.set r.val value)[row]'hrowSet)).getD col 0 := by
        unfold fields
        rw [List.getD_append_right _ _ _ _ (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        rw [show i - 2 = (1 + 2 * U) * row + col by omega]
        exact flatMap_row_getD _ row col hrowSet hcol
      rw [hfield, if_neg hHeader]
      change (if row = r.val then
          slot (UniformFractionTemplate.registerCode W value) (1 + col)
        else slot (encode W rs) i) =
          (rowFields ((rs.set r.val value)[row]'hrowSet)).getD col 0
      by_cases hRow : row = r.val
      · have hRegIndex : 1 + col < (UniformFractionTemplate.registerFields value).length := by
          simp only [UniformFractionTemplate.registerFields_length]
          omega
        have hNewBound : (rowFields value).getD col 0 ≤ W := by
          apply hNew
          rw [List.getD_eq_getElem _ _ (by simpa using hcol)]
          exact List.getElem_mem (by simpa using hcol)
        have hRowField : (UniformFractionTemplate.registerFields value).getD (1 + col) 0 =
            (rowFields value).getD col 0 := by
          change (U :: rowFields value).getD (1 + col) 0 = _
          rw [Nat.add_comm 1 col, List.getD_cons_succ]
        rw [if_pos hRow, UniformFractionTemplate.registerCode,
          UniformNatTable.slot_encode W _ _ hRegIndex, hRowField, min_eq_left hNewBound]
        simp [hRow]
      · rw [if_neg hRow, List.getElem_set_ne (Ne.symm hRow)]
        have hSlot : slot (encode W rs) i = field (encode W rs) row col := by
          unfold field
          rw [stride, hBits]
          exact congrArg (slot (encode W rs)) hIndex
        rw [hSlot, field_encode W rs hFits row col hrow hcol]

end FairDivision.Optimization.UniformFractionRegisters
