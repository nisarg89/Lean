import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateReadWriteRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateCostBound
import Mathlib.Tactic

/-!
# Uniform guarded per-gate cost

Each guarded natural field has an affine allowance in the binary
width of the declared wire count. The fixed gadget schedule has a
constant allowance. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateCostBound

open CircuitSafeTwoWireCanonicalRAM
open CircuitSafeGateRecordCanonicalRAM
open CircuitGateScheduleRAM
open CircuitGateCostBound

/-- Simplified allowance for one canonical guarded finite field. -/
theorem canonicalWireCost_eq (k : ℕ) :
    canonicalWireCost k =
      164 * Nat.size k + 296 := by
  simp [canonicalWireCost]
  omega

/-- Every genuine public gate record fits a common affine
wire-width allowance. -/
theorem safeGateRecordCost_le
    {n : ℕ} (gate : PureGate n) :
    safeGateRecordCost gate ≤
      492 * Nat.size n + 1288 := by
  cases gate with
  | neg u v =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      simp only [safeGateRecordCost,
        canonicalWireCost_eq]
      omega
  | nor u v w =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      have hw := wire_size_le_declared w
      simp only [safeGateRecordCost,
        canonicalWireCost_eq]
      omega
  | purify u v w =>
      have hu := wire_size_le_declared u
      have hv := wire_size_le_declared v
      have hw := wire_size_le_declared w
      simp only [safeGateRecordCost,
        canonicalWireCost_eq]
      omega

/-- One accepted guarded read/write/increment pass has a uniform
physical instruction budget. -/
theorem safeGatePassCost_le
    {n : ℕ} (gate : PureGate n) :
    safeGateRecordCost gate + 6 +
      scheduleCost (gateSchedule gate) +
        68 + 4 ≤
          492 * Nat.size n + 1570 := by
  have hrecord :=
    safeGateRecordCost_le gate
  have hschedule :=
    gateSchedule_cost_le gate
  omega

end CircuitSafeGateCostBound
end FairDivision.FE.Hardness
