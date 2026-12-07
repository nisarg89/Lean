import Mathlib.Data.List.GetD
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import Complexitylib.Tactic.PolyTime
import Mathlib.Tactic

/-!
# Polynomial-time internal tables for uniform circuit construction

A table has a unary width header and equally wide unary fields. Numeric
addresses, operation tags and literal fields used here are polynomially
bounded; this internal representation therefore has polynomial length.
It is not the manuscript's public input/output encoding. Total readers count
true bits in the requested field, so malformed words have specified results.

The FP proofs below reuse Complexitylib's actual machine-based bounded-loop,
bit-access and arithmetic closure theorems. They do not assign unit cost to
arbitrary Lean functions.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformNatTable

open Complexity
open Complexity.Tactic.PolyTime

/-- Values larger than the field width are clipped on all inputs. -/
def field (width value : ℕ) : List Bool :=
  List.replicate (min value width) true ++ List.replicate (width - value) false

@[simp] theorem field_length (width value : ℕ) : (field width value).length = width := by
  simp only [field, List.length_append, List.length_replicate]
  omega

def encode (width : ℕ) (values : List ℕ) : List Bool :=
  pair (List.replicate width true) (values.flatMap (field width))

def width (z : List Bool) : ℕ := (pairFst z).length

def payload (z : List Bool) : List Bool := pairSnd z

def count (z : List Bool) : ℕ := (payload z).length / width z

/-- Total natural reader, including truncated and noncanonical fields. -/
def slot (z : List Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (width z),
    if (payload z).getD (width z * i + j) false then 1 else 0

@[simp] theorem width_encode (W : ℕ) (values : List ℕ) : width (encode W values) = W := by
  simp [width, encode]

@[simp] theorem payload_encode (W : ℕ) (values : List ℕ) :
    payload (encode W values) = values.flatMap (field W) := by simp [payload, encode]

@[simp] theorem payload_length (W : ℕ) (values : List ℕ) :
    (payload (encode W values)).length = W * values.length := by
  simpa only [payload_encode] using
    FixedBlockWordSlices.flatMap_length values (field W) W (fun x _=>field_length W x)

@[simp] theorem count_encode (W : ℕ) (hW : 0 < W) (values : List ℕ) :
    count (encode W values) = values.length := by
  simp [count, payload_length, Nat.mul_comm W, Nat.mul_div_left _ hW]

theorem slot_le_width (z : List Bool) (i : ℕ) : slot z i ≤ width z := by
  calc
    slot z i ≤ ∑ _j ∈ Finset.range (width z), 1 :=
      Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = width z := by simp

theorem field_getD (W n j : ℕ) (hj : j < W) :
    (field W n).getD j false = decide (j < min n W) := by
  by_cases h : j<min n W
  · unfold field
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_replicate] using h)]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_replicate] using h)]
    simp [h]
  · unfold field
    rw [List.getD_append_right _ _ _ _ (by
      simpa only [List.length_replicate] using Nat.le_of_not_gt h)]
    simp [h]

theorem flatMap_field_getD (W : ℕ) (values : List ℕ) (i j : ℕ)
    (hi : i<values.length) (hj : j<W) :
    (values.flatMap (field W)).getD (W*i+j) false=
      (field W (values.getD i 0)).getD j false := by
  have hField := FixedBlockWordSlices.flatMap_field values (field W) W
    (fun x _ => field_length W x) ⟨i,hi⟩ ⟨j,hj⟩
  simp only [Fin.getElem_fin] at hField
  have hFlatLength : (values.flatMap (field W)).length = W*values.length :=
    FixedBlockWordSlices.flatMap_length values (field W) W
      (fun x _ => field_length W x)
  have hIndex : W*i+j < (values.flatMap (field W)).length := by
    rw [hFlatLength]
    have hNext := Nat.mul_le_mul_left W (Nat.succ_le_of_lt hi)
    nlinarith only [hNext,hj]
  have hLocal : j < (field W values[i]).length := by
    simpa only [field_length] using hj
  -- Both reads are in range, so the generic slice theorem's default
  -- parameter is immaterial. Normalize through actual list elements.
  rw [List.getD_eq_getElem _ _ hIndex,
    List.getD_eq_getElem _ _ hLocal] at hField
  rw [List.getD_eq_getElem values 0 hi,
    List.getD_eq_getElem _ _ hIndex, List.getD_eq_getElem _ _ hLocal]
  exact hField

theorem slot_encode (W : ℕ) (values : List ℕ) (i : ℕ) (hi : i < values.length) :
    slot (encode W values) i = min (values.getD i 0) W := by
  simp only [slot, width_encode, payload_encode]
  have hterm : ∀ j ∈ Finset.range W,
      (if (values.flatMap (field W)).getD (W * i + j) false then 1 else 0) =
        if j < min (values.getD i 0) W then 1 else 0 := by
    intro j hj
    rw [flatMap_field_getD W values i j hi (Finset.mem_range.mp hj),
      field_getD W _ j (Finset.mem_range.mp hj)]
    simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.card_filter]
  have hFilter : (Finset.range W).filter (fun j=>j<min (values.getD i 0) W)=
      Finset.range (min (values.getD i 0) W) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [hFilter,Finset.card_range]

theorem field_mem_FP {W n : List Bool → ℕ} (hW : UnaryFn W) (hn : UnaryFn n) :
    (fun z => field (W z) (n z)) ∈ FP := by
  unfold field
  exact Cobham.appendFn_mem_FP ((hn.min hW).replicate_mem_FP true)
    ((hW.sub hn).replicate_mem_FP false)

theorem width_unary : UnaryFn width := UnaryFn.length Cobham.fstBlock_mem_FP

theorem payload_mem_FP : payload ∈ FP := Cobham.sndBlock_mem_FP

theorem count_unary : UnaryFn count :=
  (UnaryFn.length payload_mem_FP).div width_unary

/-- Arbitrary computed slot indices, with an actual unary-time certificate. -/
theorem slot_unary {i : List Bool → ℕ} (hi : UnaryFn i) :
    UnaryFn (fun z => slot z (i z)) := by
  have hPos : UnaryFn (fun u => width (pairFst u) * i (pairFst u) + (pairSnd u).length) :=
    (width_unary.lift.mul hi.lift).add UnaryFn.index
  have hBit : FPPred (fun u => (payload (pairFst u)).getD
      (width (pairFst u) * i (pairFst u) + (pairSnd u).length) false = true) :=
    FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP payload_mem_FP) hPos
  have hTerm : UnaryFn (fun u => if (payload (pairFst u)).getD
      (width (pairFst u) * i (pairFst u) + (pairSnd u).length) false then 1 else 0) := by
    simpa using UnaryFn.ite hBit (UnaryFn.const 1) (UnaryFn.const 0)
  exact (width_unary.sum hTerm).of_eq (fun z => by
    simp only [Function.comp_apply,slot,pairFst_pair,pairSnd_pair,List.length_replicate])

/-- The table and its index may both be computed from an enclosing context. -/
theorem slot_computed_unary {table : List Bool → List Bool} {i : List Bool → ℕ}
    (ht : table ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => slot (table z) (i z)) := by
  have hWidth : UnaryFn (fun z => width (table z)) := width_unary.comp ht
  have hPayload : (fun z => payload (table z)) ∈ FP := mem_FP_comp ht payload_mem_FP
  have hPos : UnaryFn (fun u => width (table (pairFst u)) * i (pairFst u) +
      (pairSnd u).length) := (hWidth.lift.mul hi.lift).add UnaryFn.index
  have hBits : (fun u=>payload (table (pairFst u)))∈FP :=
    mem_FP_of_eq (mem_FP_comp Cobham.fstBlock_mem_FP hPayload) (fun _ => rfl)
  have hBit : FPPred (fun u => (payload (table (pairFst u))).getD
      (width (table (pairFst u)) * i (pairFst u) + (pairSnd u).length) false = true) :=
    FPPred.getBit hBits hPos
  have hTerm : UnaryFn (fun u => if (payload (table (pairFst u))).getD
      (width (table (pairFst u)) * i (pairFst u) + (pairSnd u).length) false then 1 else 0) := by
    simpa using UnaryFn.ite hBit (UnaryFn.const 1) (UnaryFn.const 0)
  exact (hWidth.sum hTerm).of_eq (fun z => by
    simp only [Function.comp_apply,slot,pairFst_pair,pairSnd_pair,List.length_replicate])

/-- Flat fixed-record output driven by an actual FP per-field rule. -/
def produce (W n value : List Bool → ℕ) (z : List Bool) : List Bool :=
  pair (List.replicate (W z) true)
    (catRange (fun u => field (W (pairFst u)) (value u))
      (pair (List.replicate (n z) true) z))

theorem produce_mem_FP {W n value : List Bool → ℕ}
    (hW : UnaryFn W) (hn : UnaryFn n) (hv : UnaryFn value) :
    produce W n value ∈ FP := by
  have hField := field_mem_FP hW.lift hv
  have hRange : (fun z => catRange (fun u => field (W (pairFst u)) (value u))
      (pair (List.replicate (n z) true) z)) ∈ FP :=
    mem_FP_comp (mem_FP_pair hn.mem_FP id_mem_FP) (catRange_mem_FP hField)
  exact mem_FP_pair hW.mem_FP hRange

theorem produce_eq (W n value : List Bool → ℕ) (z : List Bool) :
    produce W n value z = encode (W z)
      ((List.range (n z)).map fun i => value (pair z (List.replicate i true))) := by
  simp [produce, encode, catRange, List.flatMap_map]

end FairDivision.Optimization.UniformNatTable
