import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePrefix
import Mathlib.Tactic

/-!
# Capacity bounds for the physical circuit-gate loop

At every gate cursor the generated sparse index prefix fits in seven
cells per source gate. The bound includes repeated graph edges, because
the physical writer records occurrences before the later idempotent
marker.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGatePrefix

open CircuitGateTableLists

/-- A flattened prefix is no longer than the complete flattened table. -/
theorem generatedEdgePrefix_length_le_total
    {n m : ℕ} (C : PureCircuit n m) (k : ℕ) :
    (generatedEdgePrefix C k).length ≤
      (thresholdCircuitEdgeIndexList C).length := by
  have hsplit := List.take_append_drop k
    (gateIndexRecords C)
  have hflat := congrArg List.flatten hsplit
  rw [List.flatten_append,
    gateIndexRecords_flatten] at hflat
  have hlen := congrArg List.length hflat
  simp only [List.length_append] at hlen
  unfold generatedEdgePrefix
  omega

/-- The full sparse index list needs at most seven cells per gate. -/
theorem totalEdgeIndex_length_le_seven
    {n m : ℕ} (C : PureCircuit n m) :
    (thresholdCircuitEdgeIndexList C).length ≤ 7 * m :=
  thresholdCircuitEdgeIndexList_length_le C

/-- Every intermediate prefix fits the same fixed allocation. -/
theorem generatedEdgePrefix_length_le_seven
    {n m : ℕ} (C : PureCircuit n m) (k : ℕ) :
    (generatedEdgePrefix C k).length ≤ 7 * m := by
  exact (generatedEdgePrefix_length_le_total C k).trans
    (totalEdgeIndex_length_le_seven C)

/-- The next gate's cursor is exactly the previous cursor plus that
gate's number of numeric edges. -/
theorem generatedEdgePrefix_length_step
    {n m : ℕ} (C : PureCircuit n m)
    (k : ℕ) (hk : k < m) :
    (generatedEdgePrefix C (k + 1)).length =
      (generatedEdgePrefix C k).length +
        (thresholdGateNumericFormula
          ⟨k, hk⟩ (C.gate ⟨k, hk⟩)).length := by
  rw [generatedEdgePrefix_step C k hk,
    List.length_append]

end CircuitGatePrefix
end FairDivision.FE.Hardness
