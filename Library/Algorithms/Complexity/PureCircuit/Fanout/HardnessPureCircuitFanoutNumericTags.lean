import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSlotCode
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# Numeric wire and gate addresses of the constructive fanout compiler

The tagged semantic circuit uses old wires, two fresh wires per input
occurrence, one sink-NOR output per old wire, and two closing wires.
These formulas identify those semantic tags with the additions and
multiplications used by the physical descriptor producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The dense slot address is the executable gate-major list index. -/
theorem slotCode_val (slot : C.InputSlot) :
    (C.slotCode slot).val = C.allInputSlots.idxOf slot := by
  simp [slotCode,
    List.Nodup.getEquivOfForallMemList,
    Equiv.trans_apply, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast]

theorem closedWireCode_old_numeric (u : Fin n) :
    (C.closedWireCode C.slotCode (C.oldTag u)).val = u.val := by
  simp [closedWireCode, oldTag,
    finSumFinEquiv, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast]

theorem closedWireCode_leaf_numeric (slot : C.InputSlot) :
    (C.closedWireCode C.slotCode (C.leafTag slot)).val =
      n + 2 * (C.slotCode slot).val := by
  simp [closedWireCode, leafTag, slotBoolCode,
    finSumFinEquiv, finProdFinEquiv,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast, finTwoEquiv]

theorem closedWireCode_continuation_numeric (slot : C.InputSlot) :
    (C.closedWireCode C.slotCode (C.continuationTag slot)).val =
      n + 2 * (C.slotCode slot).val + 1 := by
  simp [closedWireCode, continuationTag, slotBoolCode,
    finSumFinEquiv, finProdFinEquiv,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast, finTwoEquiv]
  omega

theorem closedWireCode_sinkNor_numeric (u : Fin n) :
    (C.closedWireCode C.slotCode (C.sinkNorTag u)).val =
      n + 2 * C.fanoutSlotCount + u.val := by
  simp [closedWireCode, sinkNorTag, slotBoolCode, sinkCycleCode,
    finSumFinEquiv, finProdFinEquiv,
    Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast, Nat.mul_comm, Nat.add_assoc]

theorem closedWireCode_cycle_numeric (b : Bool) :
    (C.closedWireCode C.slotCode (C.cycleTag b)).val =
      2 * n + 2 * C.fanoutSlotCount + (if b then 1 else 0) := by
  cases b <;>
    simp [closedWireCode, cycleTag, slotBoolCode, sinkCycleCode,
      finSumFinEquiv, finProdFinEquiv,
      Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast, finTwoEquiv] <;> omega

theorem closedGateCode_raw_numeric (g : Fin gates) :
    (C.closedGateCode C.slotCode (.inl g)).val = g.val := by
  simp [closedGateCode, finSumFinEquiv, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast]

theorem closedGateCode_fanout_numeric (slot : C.InputSlot) :
    (C.closedGateCode C.slotCode (.inr (.inl slot))).val =
      gates + (C.slotCode slot).val := by
  simp [closedGateCode, finSumFinEquiv, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast]

theorem closedGateCode_sink_numeric (u : Fin n) :
    (C.closedGateCode C.slotCode (.inr (.inr (.inl u)))).val =
      gates + C.fanoutSlotCount + u.val := by
  simp [closedGateCode, sinkCycleCode,
    finSumFinEquiv, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast]
  omega

theorem closedGateCode_cycle_numeric (b : Bool) :
    (C.closedGateCode C.slotCode (.inr (.inr (.inr b)))).val =
      gates + C.fanoutSlotCount + n + (if b then 1 else 0) := by
  cases b <;>
    simp [closedGateCode, sinkCycleCode,
      finSumFinEquiv, Equiv.cast_apply, Fin.cast_eq_cast', Fin.val_cast, finTwoEquiv] <;> omega

end PureCircuit
end FairDivision.FE.Hardness
