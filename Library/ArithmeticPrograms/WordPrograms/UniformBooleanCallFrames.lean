import ArithmeticPrograms.WordPrograms.UniformBooleanCall
import ArithmeticPrograms.WordPrograms.UniformRegisterBounds

/-! Canonical literal frames for the uniform Boolean-call address induction. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBooleanCall

open Complexity Std.Sat AIGRawBuilder AIGExpression RationalAIGMacros UniformNatTable
open UniformCompilerTemplate FairDivision.FE

variable {K U W n o g : ℕ}

def stateCode (W : ℕ) (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire) : Word :=
  pair (pair (UniformBooleanCircuitTable.encode W C)
    (UniformFractionRegisters.encode W (List.ofFn input)))
    (pair (UniformAIG.encode W aig)
      (pair (List.replicate k true) (UniformVectorTable.encode W (UniformVectorTable.addresses cell))))

def requestCode (W : ℕ) (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) : Word :=
  pair (UniformAIG.encode W aig) (pair (UniformBooleanCircuitTable.encode W C)
    (UniformFractionRegisters.encode W (List.ofFn input)))

@[simp] theorem stateCode_graph (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire) :
    graph (stateCode W C input aig k cell) = UniformAIG.encode W aig := by simp [stateCode, graph]

@[simp] theorem stateCode_cursor (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (k : ℕ) (cell : Fin g → Wire) :
    cursor (stateCode W C input aig k cell) = k := by simp [stateCode, cursor]

/-- Every raw field read is bounded by its table width even on malformed
rows. Thus preparation itself never needs a gate-validity oracle. -/
theorem metadataField_le (z : Word)
    (hCircuit : width (circuit z) = W) (hInput : width (inputBank z) = W)
    (hWires : width (wires z) = W) (i : ℕ) :
    metadataField (pair z (List.replicate i true)) ≤ W := by
  have hBit : bitWidth z ≤ W := by
    simpa [bitWidth, UniformFractionRegisters.bitWidth, hInput] using slot_le_width (inputBank z) 0
  have hField (j : ℕ) : gateField z j ≤ W := by
    simpa [gateField, UniformBooleanCircuitTable.field, hCircuit] using
      slot_le_width (circuit z) (3 + UniformBooleanCircuitTable.outputs (circuit z) + 3 * cursor z + j)
  have hWire (j : ℕ) : UniformVectorTable.get (wires z) j ≤ W := by
    simpa [UniformVectorTable.get, hWires] using slot_le_width (wires z) (1 + j)
  have hLeft : left z ≤ W := by unfold left; split_ifs <;> first | exact Nat.zero_le W | exact hField 1 | exact hWire _
  have hRight : right z ≤ W := by unfold right; split_ifs <;> first | exact hWire _ | exact Nat.zero_le W
  have hInputField (r c : ℕ) : UniformFractionRegisters.field (inputBank z) r c ≤ W := by
    simpa [UniformFractionRegisters.field, hInput] using
      slot_le_width (inputBank z) (2 + UniformFractionRegisters.stride (inputBank z) * r + c)
  simp only [metadataField, pairFst_pair, pairSnd_pair, List.length_replicate]
  split_ifs <;> first | exact hBit | exact hLeft | exact hRight | exact hInputField _ _ | exact hField 0

theorem prepared_slot (z : Word)
    (hGraph : width (graph z) = W) (hCircuit : width (circuit z) = W)
    (hInput : width (inputBank z) = W) (hWires : width (wires z) = W)
    (i : ℕ) (hi : i < 4 + bitWidth z) :
    slot (pairSnd (prepare z)) i = metadataField (pair z (List.replicate i true)) := by
  simp only [prepare, pairSnd_pair]
  apply UniformNatTable.produce_slot
  · exact hi
  · simpa [hGraph] using metadataField_le z hCircuit hInput hWires i

/-- All exact metadata facts used for one actual native gate. -/
structure GateMetadata (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (cell : Fin g → Wire) (k : Fin g) (data : Word) : Prop where
  bitWidth : wordWidth data = U
  tag : slot data (3 + U) = (UniformBooleanCircuitTable.gateFields (C.gate k)).getD 0 0
  left : slot data 1 = match C.gate k with
    | .input _ => 0 | .constant b => b.toNat | .negate i => (cell i).val
    | .conj i _ | .disj i _ | .exclusiveOr i _ => (cell i).val
  right : slot data 2 = match C.gate k with
    | .conj _ j | .disj _ j | .exclusiveOr _ j => (cell j).val | _ => 0
  input : ∀ j : Fin n, C.gate k = .input j → ∀ i : Fin U,
    slot data (3 + i.val) = ((input j).numerator i).val

theorem state_metadata (C : BoolCircuit n o g) (input : Fin n → FractionRegister U)
    (aig : AIG (Fin K)) (cell : Fin g → Wire) (k : Fin g)
    (hC : UniformBooleanCircuitTable.Fits W C)
    (hi : UniformFractionRegisters.Fits W (List.ofFn input))
    (hG : g ≤ W) (hc : ∀ v ∈ UniformVectorTable.addresses cell, v ≤ W) :
    GateMetadata C input cell k (pairSnd (prepare (stateCode W C input aig k.val cell))) := by
  let z := stateCode W C input aig k.val cell
  have hGraph : width (graph z) = W := by simp [z, stateCode, graph, UniformAIG.encode]
  have hCircuit : width (circuit z) = W := by
    simp [z, stateCode, circuit, retained, UniformBooleanCircuitTable.encode]
  have hInput : width (inputBank z) = W := by
    simp [z, stateCode, inputBank, retained, UniformFractionRegisters.encode]
  have hWires : width (wires z) = W := by simp [z, stateCode, wires, UniformVectorTable.encode]
  have hUW : U ≤ W := hi _ (by simp [UniformFractionRegisters.fields])
  have hBit : bitWidth z = U := by
    simp [z, stateCode, bitWidth, inputBank, retained, UniformFractionRegisters.bitWidth,
      UniformFractionRegisters.encode, UniformFractionRegisters.fields,
      UniformNatTable.slot_encode, min_eq_left hUW]
  have hF (i : ℕ) (hii : i < 3) : gateField z i =
      (UniformBooleanCircuitTable.gateFields (C.gate k)).getD i 0 := by
    simpa [z, stateCode, gateField, circuit, retained, cursor] using
      UniformBooleanCircuitTable.field_encode W C hC k i hii
  have hRead (i : Fin g) : UniformVectorTable.get (wires z) i.val = (cell i).val := by
    simpa [z, stateCode, wires, UniformCompilerTemplate.registerCode] using
      vectorCode_get cell hG hc i
  have hSlot (i : ℕ) (hii : i < 4 + U) := prepared_slot z hGraph hCircuit hInput hWires i (by omega)
  constructor
  · simpa [wordWidth, metadataField, hBit] using hSlot 0 (by omega)
  · rw [hSlot (3 + U) (by omega)]
    simp only [metadataField, pairFst_pair, pairSnd_pair, List.length_replicate, hBit,
      show 3 + U ≠ 0 by omega, show 3 + U ≠ 1 by omega, show 3 + U ≠ 2 by omega,
      Nat.lt_irrefl, if_false, tag]
    exact hF 0 (by decide)
  · rw [hSlot 1 (by omega)]
    cases hGate : C.gate k <;>
      simp [metadataField, left, tag, hF, hGate, UniformBooleanCircuitTable.gateFields, hRead]
  · rw [hSlot 2 (by omega)]
    cases hGate : C.gate k <;>
      simp [metadataField, right, tag, hF, hGate, UniformBooleanCircuitTable.gateFields, hRead]
  · intro j hj i
    rw [hSlot (3 + i.val) (by omega)]
    have hField : gateField z 1 = j.val := by
      simpa [hj, UniformBooleanCircuitTable.gateFields] using hF 1 (by decide)
    simp only [metadataField, pairFst_pair, pairSnd_pair, List.length_replicate,
      show 3 + i.val ≠ 0 by omega, show 3 + i.val ≠ 1 by omega, show 3 + i.val ≠ 2 by omega,
      if_false, hBit, Nat.add_lt_add_left i.isLt 3, if_true, hField,
      show 1 + (3 + i.val) - 3 = 1 + i.val by omega]
    have hRow := UniformFractionRegisters.field_encode W (List.ofFn input) hi j.val
      (1 + i.val) (by simp) (by omega)
    have hEntry : ((UniformVectorTable.addresses (input j).numerator ++
        UniformVectorTable.addresses (input j).denominator).getD i.val 0) =
        ((input j).numerator i).val := by
      rw [List.getD_append _ _ _ _ (by simpa using i.isLt), UniformVectorTable.addresses_getD]
    simpa only [z, stateCode, inputBank, retained, pairFst_pair, pairSnd_pair,
      List.getElem_ofFn, UniformFractionRegisters.rowFields, Nat.add_comm 1 i.val,
      List.getD_cons_succ, hEntry] using hRow

end FairDivision.Optimization.UniformBooleanCall
