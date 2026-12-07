import ArithmeticPrograms.WordPrograms.UniformNatTable
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore

/-!
# Canonical retained source component of the uniform EOL field compiler

The internal table is `[N,gs,gp]`, source bits, successor outputs,
predecessor outputs, then successor and predecessor gate rows of three
fields each. Gate tags are input=0, constant=1, not=2, and=3, or=4, xor=5.
The original gate tables are retained separately from the emitted rational
Program; a pointer instruction names their tag and actual output index.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformInput

open FairDivision.Optimization
open Complexity Complexity.Tactic.PolyTime
open scoped BigOperators

variable {N gs gp : ℕ}

def gateFields {inputs gates : ℕ} : BoolGate inputs gates → List ℕ
  | .input i => [0, i.val, 0]
  | .constant b => [1, if b then 1 else 0, 0]
  | .negate i => [2, i.val, 0]
  | .conj i j => [3, i.val, j.val]
  | .disj i j => [4, i.val, j.val]
  | .exclusiveOr i j => [5, i.val, j.val]

def values (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) : List ℕ :=
  [N, gs, gp] ++ List.ofFn (fun i => if source i then 1 else 0) ++
    List.ofFn (fun i => (C.successor.output i).val) ++
    List.ofFn (fun i => (C.predecessor.output i).val) ++
    (List.ofFn (fun i => gateFields (C.successor.gate i))).flatten ++
    (List.ofFn (fun i => gateFields (C.predecessor.gate i))).flatten

def width (N gs gp : ℕ) : ℕ := N + gs + gp + 10000

def encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) : List Bool :=
  UniformNatTable.encode (width N gs gp) (values C source)

def bits (z : List Bool) : ℕ := UniformNatTable.slot z 0
def successorGates (z : List Bool) : ℕ := UniformNatTable.slot z 1
def predecessorGates (z : List Bool) : ℕ := UniformNatTable.slot z 2
def sourceBit (z : List Bool) (i : ℕ) : ℕ := if UniformNatTable.slot z (3 + i) = 0 then 0 else 1

def dimension (z : List Bool) : ℕ := 3 * bits z + 1

@[polytime] theorem bits_unary : UnaryFn bits := UniformNatTable.slot_unary (UnaryFn.const 0)
@[polytime] theorem successorGates_unary : UnaryFn successorGates := UniformNatTable.slot_unary (UnaryFn.const 1)
@[polytime] theorem predecessorGates_unary : UnaryFn predecessorGates := UniformNatTable.slot_unary (UnaryFn.const 2)
@[polytime] theorem dimension_unary : UnaryFn dimension := by polytime [dimension]

@[polytime] theorem sourceBit_unary {source : List Bool → List Bool} {i : List Bool → ℕ}
    (hs : source ∈ FP) (hi : UnaryFn i) : UnaryFn (fun z => sourceBit (source z) (i z)) := by
  have hSlot := UniformNatTable.slot_computed_unary hs ((UnaryFn.const 3).add hi)
  unfold sourceBit
  polytime

theorem values_bounded (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    ∀ v ∈ values C source, v ≤ width N gs gp := by
  intro v hv
  simp only [values, List.mem_append, or_assoc] at hv
  rcases hv with hHeader | hSource | hSuccOut | hPredOut | hSuccGate | hPredGate
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hHeader
    rcases hHeader with rfl | rfl | rfl <;> dsimp [width] <;> omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hSource
    split_ifs <;> dsimp [width] <;> omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hSuccOut
    have := (C.successor.output i).isLt
    dsimp [width]
    omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hPredOut
    have := (C.predecessor.output i).isLt
    dsimp [width]
    omega
  · obtain ⟨row, hRow, hv⟩ := List.mem_flatten.mp hSuccGate
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRow
    cases hGate : C.successor.gate i <;>
      simp only [hGate, gateFields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    all_goals rcases hv with rfl | rfl | rfl
    all_goals
      dsimp [width]
      first | omega | (split_ifs <;> omega)
  · obtain ⟨row, hRow, hv⟩ := List.mem_flatten.mp hPredGate
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRow
    cases hGate : C.predecessor.gate i <;>
      simp only [hGate, gateFields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    all_goals rcases hv with rfl | rfl | rfl
    all_goals
      dsimp [width]
      first | omega | (split_ifs <;> omega)

private theorem slot_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (i : ℕ) (hi : i < (values C source).length) :
    UniformNatTable.slot (encode C source) i = (values C source).getD i 0 := by
  rw [encode, UniformNatTable.slot_encode _ _ _ hi]
  apply min_eq_left
  apply values_bounded C source
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

@[simp] theorem bits_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    bits (encode C source) = N := by
  simpa [bits, values] using slot_encode C source 0 (by simp [values])

@[simp] theorem successorGates_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    successorGates (encode C source) = gs := by
  simpa [successorGates, values] using slot_encode C source 1 (by simp [values])

@[simp] theorem predecessorGates_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    predecessorGates (encode C source) = gp := by
  simpa [predecessorGates, values] using slot_encode C source 2 (by simp [values])

@[simp] theorem sourceBit_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (i : Fin N) :
    sourceBit (encode C source) i.val = if source i then 1 else 0 := by
  have h := slot_encode C source (3 + i.val) (by simp [values]; omega)
  simp only [values, List.append_assoc] at h
  rw [List.getD_append_right _ _ 0 _ (by simp)] at h
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at h
  rw [List.getD_append _ _ 0 _ (by simpa using i.isLt)] at h
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)] at h
  simp only [List.getElem_ofFn] at h
  cases hBit : source i <;> simp [sourceBit, h, hBit]

@[simp] theorem dimension_encode (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    dimension (encode C source) = 3 * N + 1 := by simp [dimension]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformInput
