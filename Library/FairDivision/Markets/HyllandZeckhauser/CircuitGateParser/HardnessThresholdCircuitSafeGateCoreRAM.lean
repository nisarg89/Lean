import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordProgram
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateRecordReadyRAM
import Mathlib.Tactic

/-! Fixed guarded gate execution and the maximum numeric edge record size. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateReadWriteRAM

open Lax808846Proofs.Imp
open CircuitSafeGateRecordProgram CircuitGateRecordReadyRAM CircuitGateScheduleRAM

/-- The invalid branch never touches the edge-index array. -/
def safeReadAndWriteGate : Com :=
  .seq readSafeGateRecord
    (.ite (.eq (.var "input.valid")
        (.lit 1))
      (.seq normalizeUnusedWire
        writeGateIndices)
      .skip)

end CircuitSafeGateReadWriteRAM

namespace CircuitSafeGateCostBound

open CircuitGateScheduleRAM

/-- Every pure gate emits at most seven numeric gadget indices. -/
theorem thresholdGateNumericFormula_length_le_seven
    {n m : ℕ} (g : Fin m)
    (gate : PureGate n) :
    (thresholdGateNumericFormula
      g gate).length ≤ 7 := by
  cases gate <;>
    simp [thresholdGateNumericFormula,
      thresholdCycleNumericIndices]

end CircuitSafeGateCostBound
end FairDivision.FE.Hardness
