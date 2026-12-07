import Algorithms.Complexity.EndOfLine.PublicWords.HardnessEndOfLinePublicScalarValidity
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformInput
import Mathlib.Tactic

/-!
# Exact public producer to typed uniform-source table agreement

The physical all-word FP table has exactly the same header, zero source,
output addresses and three-natural gate records as UniformInput.encode
applied to the explicit well-scoped normalized circuit pair. No extensional
or abstract compiler assumption is used.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PublicSourceTableAgreement

open Complexity PublicSourceTable PublicSourceScoped
open FairDivision.Optimization

abbrev Word := List Bool

private theorem constant_left (source : Word) (side : Bool) (i : ℕ)
    (hTag : rowTag source side i = 1) : rowLeft source side i = 0 := by
  unfold rowTag at hTag
  unfold rowLeft
  split_ifs at * <;> simp_all

/-- Every typed gate's literal fields are the exact physical row. -/
theorem gateFields_gate (source : Word) (side : Bool) (i : Fin (gateCount source)) :
    FieldProgram.UniformInput.gateFields (PublicSourceScoped.gate source side i) =
      [rowTag source side i.val, rowLeft source side i.val, rowRight source side i.val] := by
  rcases rowTag_cases source side i.val with h0 | h1 | h2 | h3 | h4
  · simp [PublicSourceScoped.gate, h0, FieldProgram.UniformInput.gateFields, rowRight]
  · have hLeft := constant_left source side i.val h1
    simp [PublicSourceScoped.gate, h1, hLeft, FieldProgram.UniformInput.gateFields, rowRight]
  · simp [PublicSourceScoped.gate, h2, FieldProgram.UniformInput.gateFields, rowRight]
  · simp [PublicSourceScoped.gate, h3, FieldProgram.UniformInput.gateFields]
  · simp [PublicSourceScoped.gate, h4, FieldProgram.UniformInput.gateFields]

def rows (source : Word) (side : Bool) : List ℕ :=
  (List.ofFn (fun i : Fin (gateCount source) =>
    [rowTag source side i.val, rowLeft source side i.val, rowRight source side i.val])).flatten

private theorem fixed_flatten_length (xs : List (List ℕ))
    (h : ∀ row ∈ xs, row.length = 3) : xs.flatten.length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
      have hRow := h row (by simp)
      have hTail : ∀ r ∈ xs, r.length = 3 := by intro r hr; exact h r (by simp [hr])
      simp [List.flatten_cons, hRow, ih hTail]
      omega

private theorem fixed_flatten_getD (xs : List (List ℕ))
    (h : ∀ row ∈ xs, row.length = 3) (i k : ℕ) (hi : i < xs.length) (hk : k < 3) :
    xs.flatten.getD (3 * i + k) 0 = (xs.getD i []).getD k 0 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons row xs ih =>
      have hRow := h row (by simp)
      have hTail : ∀ r ∈ xs, r.length = 3 := by intro r hr; exact h r (by simp [hr])
      cases i with
      | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getD_cons_zero]
          rw [List.getD_append _ _ 0 k (by omega)]
      | succ i =>
          have hi' : i < xs.length := by simpa using hi
          simp only [List.flatten_cons, List.getD_cons_succ]
          rw [List.getD_append_right _ _ 0 _ (by omega)]
          have hIndex : 3 * (i + 1) + k - row.length = 3 * i + k := by omega
          rw [hIndex]
          exact ih hTail i hi' 

@[simp] theorem rows_length (source : Word) (side : Bool) :
    (rows source side).length = 3 * gateCount source := by
  apply (fixed_flatten_length _ ?_).trans
  · simp
  · intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    rfl

/-- Exact scalar component lookup in the flat physical gate table. -/
theorem rows_getD (source : Word) (side : Bool) (i k : ℕ)
    (hi : i < gateCount source) (hk : k < 3) :
    (rows source side).getD (3 * i + k) 0 = rowField source side i k := by
  have h := fixed_flatten_getD
    (List.ofFn (fun j : Fin (gateCount source) =>
      [rowTag source side j.val, rowLeft source side j.val, rowRight source side j.val]))
    (by intro row hr; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; rfl) i k (by simpa using hi) hk
  dsimp [rows]
  rw [h]
  have hRow :
      (List.ofFn (fun j : Fin (gateCount source) =>
        [rowTag source side j.val, rowLeft source side j.val, rowRight source side j.val])).getD i [] =
        [rowTag source side i, rowLeft source side i, rowRight source side i] := by
    rw [List.getD_eq_getElem _ [] (by simpa using hi)]
    simp only [List.getElem_ofFn]
  rw [hRow]
  interval_cases k <;> simp [rowField]

theorem typed_rows_eq (source : Word) (side : Bool) :
    (List.ofFn (fun i => FieldProgram.UniformInput.gateFields ((PublicSourceScoped.circuit source side).gate i))).flatten = rows source side := by
  simp only [PublicSourceScoped.circuit, gateFields_gate]
  rfl

/-- Literal typed source values expanded into the physical six blocks. -/
theorem values_eq (source : Word) :
    FieldProgram.UniformInput.values (PublicSourceScoped.circuits source) (fun _ => false) =
      [PublicSourceTable.bits source, gateCount source, gateCount source] ++
      List.replicate (PublicSourceTable.bits source) 0 ++
      List.ofFn (fun i : Fin (PublicSourceTable.bits source) => outputAddress source i.val) ++
      List.ofFn (fun i : Fin (PublicSourceTable.bits source) => outputAddress source i.val) ++
      rows source true ++ rows source false := by
  simp only [FieldProgram.UniformInput.values, PublicSourceScoped.circuits, PublicSourceScoped.circuit,
    gateFields_gate, Bool.false_eq_true, if_false, List.ofFn_const]
  all_goals rfl

@[simp] theorem values_length (source : Word) :
    (FieldProgram.UniformInput.values (PublicSourceScoped.circuits source) (fun _ => false)).length = fieldCount source := by
  rw [values_eq]
  simp [fieldCount]
  omega

/-- The bounded-range writer's per-field rule is the exact typed value. -/
theorem value_getD (source : Word) (i : ℕ) (hi : i < fieldCount source) :
    value (pair source (List.replicate i true)) =
      (FieldProgram.UniformInput.values (PublicSourceScoped.circuits source) (fun _ => false)).getD i 0 := by
  rw [values_eq]
  simp only [List.append_assoc]
  simp only [value, pairFst_pair, pairSnd_pair, List.length_replicate]
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h12 : i = 1 ∨ i = 2
    · rcases h12 with rfl | rfl <;> simp
    · have hHeader : 3 ≤ i := by omega
      simp only [h0, h12, if_false]
      rw [List.getD_append_right _ _ 0 i (by simpa using hHeader)]
      rw [show ([PublicSourceTable.bits source, gateCount source, gateCount source] : List ℕ).length = 3 by rfl]
      by_cases hSource : i < 3 + PublicSourceTable.bits source
      · simp only [hSource, if_true]
        rw [List.getD_append _ _ 0 (i - 3) (by simp; omega)]
        exact (List.getD_replicate 0 (by omega)).symm
      · simp only [hSource, if_false]
        rw [List.getD_append_right _ _ 0 (i - 3) (by simp; omega)]
        simp only [List.length_replicate]
        by_cases hSuccOut : i < 3 + 2 * PublicSourceTable.bits source
        · simp only [hSuccOut, if_true]
          have hIndex : i - 3 - PublicSourceTable.bits source < PublicSourceTable.bits source := by omega
          rw [List.getD_append _ _ 0 _ (by simpa using hIndex)]
          rw [List.getD_eq_getElem _ 0 (by simpa using hIndex)]
          simp only [List.getElem_ofFn]
          apply congrArg (outputAddress source)
          omega
        · simp only [hSuccOut, if_false]
          rw [List.getD_append_right _ _ 0 (i - 3 - PublicSourceTable.bits source) (by simp; omega)]
          simp only [List.length_ofFn]
          by_cases hPredOut : i < 3 + 3 * PublicSourceTable.bits source
          · simp only [hPredOut, if_true]
            have hIndex : i - 3 - PublicSourceTable.bits source - PublicSourceTable.bits source <
                PublicSourceTable.bits source := by omega
            rw [List.getD_append _ _ 0 _ (by simpa using hIndex)]
            rw [List.getD_eq_getElem _ 0 (by simpa using hIndex)]
            simp only [List.getElem_ofFn]
            apply congrArg (outputAddress source)
            omega
          · simp only [hPredOut, if_false]
            rw [List.getD_append_right _ _ 0
              (i - 3 - PublicSourceTable.bits source - PublicSourceTable.bits source) (by simp; omega)]
            simp only [List.length_ofFn]
            by_cases hSuccGate : i < 3 + 3 * PublicSourceTable.bits source + 3 * gateCount source
            · simp only [hSuccGate, if_true]
              have hIndex : i - 3 - PublicSourceTable.bits source - PublicSourceTable.bits source -
                  PublicSourceTable.bits source = i - (3 + 3 * PublicSourceTable.bits source) := by omega
              rw [hIndex]
              rw [List.getD_append _ _ 0 _ (by simp; omega)]
              let j := i - (3 + 3 * PublicSourceTable.bits source)
              have hj : j / 3 < gateCount source := by dsimp [j]; omega
              have hk : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
              have hDecomp : j = 3 * (j / 3) + j % 3 := by omega
              have hRows := rows_getD source true (j / 3) (j % 3) hj hk
              rw [← hDecomp] at hRows
              exact hRows.symm
            · simp only [hSuccGate, if_false]
              have hIndex : i - 3 - PublicSourceTable.bits source - PublicSourceTable.bits source -
                  PublicSourceTable.bits source = i - (3 + 3 * PublicSourceTable.bits source) := by omega
              rw [hIndex]
              rw [List.getD_append_right _ _ 0 _ (by simp; omega)]
              simp only [rows_length]
              have hIndex' : i - (3 + 3 * PublicSourceTable.bits source) - 3 * gateCount source =
                  i - (3 + 3 * PublicSourceTable.bits source + 3 * gateCount source) := by omega
              rw [hIndex']
              let j := i - (3 + 3 * PublicSourceTable.bits source + 3 * gateCount source)
              have hj : j / 3 < gateCount source := by dsimp [j, fieldCount] at *; omega
              have hk : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
              have hDecomp : j = 3 * (j / 3) + j % 3 := by omega
              have hRows := rows_getD source false (j / 3) (j % 3) hj hk
              rw [← hDecomp] at hRows
              exact hRows.symm

/-- The actual total FP source word is EXACTLY the agreed typed table. -/
theorem encode_eq_uniformInput (source : Word) :
    PublicSourceTable.encode source = FieldProgram.UniformInput.encode
      (PublicSourceScoped.circuits source) (fun _ => false) := by
  rw [PublicSourceTable.encode_eq, FieldProgram.UniformInput.encode]
  have hWidth : PublicSourceTable.width source = FieldProgram.UniformInput.width
      (PublicSourceTable.bits source) (gateCount source) (gateCount source) := by
    simp [PublicSourceTable.width, FieldProgram.UniformInput.width]
    omega
  rw [hWidth]
  congr 1
  apply List.ext_getElem
  · simp [values_length]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    have h := value_getD source i (by simpa using hi)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] using h

end PublicSourceTableAgreement
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
