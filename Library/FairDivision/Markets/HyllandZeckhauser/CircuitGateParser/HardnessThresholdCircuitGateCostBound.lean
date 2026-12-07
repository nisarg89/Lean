import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateReadWriteRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleBounds
import Mathlib.Tactic

/-!
# Uniform per-gate cost budget

A gate record has at most three framed wire indices, and its gadget
writer appends at most seven edges. The resulting RAM allowance is
linear in the binary width of the declared circuit-wire count and
independent of the gate position or gate kind.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateCostBound

open CircuitGateFieldsRAM CircuitGateRecordRAM
open CircuitGateScheduleRAM

/-- One framed wire-index read has affine cost in its binary width. -/
theorem wireFieldCost_eq (k : ℕ) :
    wireFieldCost k = 34 * Nat.size k + 47 := by
  simp [wireFieldCost]
  omega

/-- Every source wire index fits the declared wire-count width. -/
theorem wire_size_le_declared
    {n : ℕ} (u : Fin n) :
    Nat.size u.val ≤ Nat.size n :=
  Nat.size_le_size (Nat.le_of_lt u.isLt)

/-- Uniform cost of parsing any canonical NEG, NOR, or PURIFY record. -/
theorem gateRecordCost_le
    {n : ℕ} (gate : PureGate n) :
    gateRecordCost gate ≤
      102 * Nat.size n + 153 := by
  cases gate with
  | neg u v =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      simp only [gateRecordCost,
        wireFieldCost_eq]
      omega
  | nor u v w =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      have hw := wire_size_le_declared w
      simp only [gateRecordCost,
        wireFieldCost_eq]
      omega
  | purify u v w =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      have hw := wire_size_le_declared w
      simp only [gateRecordCost,
        wireFieldCost_eq]
      omega

/-- Uniform cost allowance for the canonical read-and-write gate body. -/
theorem readAndWriteGate_cost_le
    {n : ℕ} (gate : PureGate n) :
    gateRecordCost gate + 6 +
      scheduleCost (gateSchedule gate) + 8 ≤
        102 * Nat.size n + 371 := by
  have hrecord := gateRecordCost_le gate
  have hsched := gateSchedule_cost_le gate
  omega

/-- The loop body also increments the current gate-position register. -/
theorem gateLoopBody_cost_le
    {n : ℕ} (gate : PureGate n) :
    gateRecordCost gate + 6 +
      scheduleCost (gateSchedule gate) + 8 + 4 ≤
        102 * Nat.size n + 375 := by
  have h := readAndWriteGate_cost_le gate
  omega

end CircuitGateCostBound
end FairDivision.FE.Hardness
