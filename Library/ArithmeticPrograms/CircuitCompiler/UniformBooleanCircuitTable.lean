import ArithmeticPrograms.WordPrograms.UniformNatTable
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore

/-!
# A shared literal gate-table codec for uniform Boolean calls

Header fields are input count, gate count and output count, followed by
output references and three scalar fields per actual gate. Tags agree with
the retained EOL pointer tables. This codec contains syntax and references.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanCircuitTable

open Complexity Complexity.Tactic.PolyTime UniformNatTable FairDivision.FE

abbrev Word := List Bool

def gateFields {n g : ℕ} : BoolGate n g → List ℕ
  | .input i => [0, i.val, 0]
  | .constant b => [1, b.toNat, 0]
  | .negate i => [2, i.val, 0]
  | .conj i j => [3, i.val, j.val]
  | .disj i j => [4, i.val, j.val]
  | .exclusiveOr i j => [5, i.val, j.val]

def values {n o g : ℕ} (C : BoolCircuit n o g) : List ℕ :=
  [n, g, o] ++ List.ofFn (fun i => (C.output i).val) ++
    (List.ofFn (fun i => gateFields (C.gate i))).flatten

def encode {n o g : ℕ} (W : ℕ) (C : BoolCircuit n o g) : Word :=
  UniformNatTable.encode W (values C)

def inputs (z : Word) : ℕ := slot z 0
def gates (z : Word) : ℕ := slot z 1
def outputs (z : Word) : ℕ := slot z 2
def output (z : Word) (i : ℕ) : ℕ := slot z (3 + i)
def field (z : Word) (gate column : ℕ) : ℕ := slot z (3 + outputs z + 3 * gate + column)

@[polytime] theorem inputs_unary : UnaryFn inputs := slot_unary (UnaryFn.const 0)
@[polytime] theorem gates_unary : UnaryFn gates := slot_unary (UnaryFn.const 1)
@[polytime] theorem outputs_unary : UnaryFn outputs := slot_unary (UnaryFn.const 2)
@[polytime] theorem output_unary {table : Word → Word} {i : Word → ℕ}
    (ht : table ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => output (table z) (i z)) := by
  apply slot_computed_unary ht
  polytime
@[polytime] theorem field_unary {table : Word → Word} {gate column : Word → ℕ}
    (ht : table ∈ FP) (hg : UnaryFn gate) (hc : UnaryFn column) :
    UnaryFn (fun z => field (table z) (gate z) (column z)) := by
  apply slot_computed_unary ht
  polytime

variable {n o g : ℕ}

def Fits (W : ℕ) (C : BoolCircuit n o g) : Prop := ∀ v ∈ values C, v ≤ W

@[simp] theorem gateFields_length (gate : BoolGate n g) : (gateFields gate).length = 3 := by
  cases gate <;> rfl

@[simp] theorem values_length (C : BoolCircuit n o g) : (values C).length = 3 + o + 3 * g := by
  have hRows : (List.ofFn (fun i => gateFields (C.gate i))).flatten.length = 3 * g := by
    simpa only [List.flatMap_id, List.length_ofFn] using
      FixedBlockWordSlices.flatMap_length
        (List.ofFn (fun i => gateFields (C.gate i))) id 3
        (by intro row hr; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
  simpa only [values, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn] using congrArg (fun k : ℕ => 3 + o + k) hRows

theorem slot_encode_exact (W : ℕ) (C : BoolCircuit n o g) (hFit : Fits W C)
    (i : ℕ) (hi : i < (values C).length) : slot (encode W C) i = (values C).getD i 0 := by
  rw [encode, UniformNatTable.slot_encode W _ i hi]
  apply min_eq_left
  apply hFit
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem header_encode (W : ℕ) (C : BoolCircuit n o g) (hFit : Fits W C) :
    inputs (encode W C) = n ∧ gates (encode W C) = g ∧ outputs (encode W C) = o := by
  constructor
  · simpa [inputs, values] using slot_encode_exact W C hFit 0 (by simp [values])
  constructor
  · simpa [gates, values] using slot_encode_exact W C hFit 1 (by simp [values])
  · simpa [outputs, values] using slot_encode_exact W C hFit 2 (by simp [values])

theorem output_encode (W : ℕ) (C : BoolCircuit n o g) (hFit : Fits W C) (i : Fin o) :
    output (encode W C) i.val = (C.output i).val := by
  have h := slot_encode_exact W C hFit (3 + i.val) (by rw [values_length]; omega)
  simp only [values, List.append_assoc] at h
  rw [List.getD_append_right _ _ 0 _ (by simp)] at h
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at h
  rw [List.getD_append _ _ 0 _ (by simpa using i.isLt)] at h
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)] at h
  simpa only [output, List.getElem_ofFn] using h

private theorem flatten_getD (rows : List (List ℕ)) (hRows : ∀ r ∈ rows, r.length = 3)
    (i j : ℕ) (hi : i < rows.length) (hj : j < 3) :
    rows.flatten.getD (3 * i + j) 0 = (rows[i]).getD j 0 := by
  simpa [List.flatMap_id] using
    FixedBlockWordSlices.flatMap_field rows id 3 hRows ⟨i, hi⟩ ⟨j, hj⟩

theorem field_encode (W : ℕ) (C : BoolCircuit n o g) (hFit : Fits W C)
    (i : Fin g) (j : ℕ) (hj : j < 3) :
    field (encode W C) i.val j = (gateFields (C.gate i)).getD j 0 := by
  rw [field, (header_encode W C hFit).2.2]
  rw [slot_encode_exact W C hFit _ (by rw [values_length]; omega)]
  simp only [values, List.append_assoc]
  rw [List.getD_append_right _ _ 0 _ (by
    simp only [List.length_cons, List.length_nil]
    omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3 + o + 3 * i.val + j - 3 = o + (3 * i.val + j) by omega]
  rw [List.getD_append_right _ _ 0 _ (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  simpa using flatten_getD (List.ofFn (fun k => gateFields (C.gate k)))
    (by intro r hr; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr; exact gateFields_length _)
    i.val j (by simpa using i.isLt) hj

end FairDivision.Optimization.UniformBooleanCircuitTable
