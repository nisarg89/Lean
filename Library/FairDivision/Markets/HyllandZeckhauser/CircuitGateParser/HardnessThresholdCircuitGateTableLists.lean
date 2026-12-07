import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordCodec
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeArithmetic
import Mathlib.Data.List.OfFn

/-!
# Ordered source gate records and ordered gadget indices

The public Pure-Circuit gate-table codec and the sparse gadget-edge
index list enumerate the same gate positions in the same order. The
physical loop uses these lists for its input suffix and filled-array
invariants.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGateTableLists

open LiteralBitEmitterRAM

/-- One public numeric-bit record per source gate. -/
def gateRecordWords {n m : ℕ}
    (C : PureCircuit n m) : List (List ℕ) :=
  List.ofFn fun g : Fin m =>
    bitWords (pureGateBits (C.gate g))

/-- One ordered numeric edge-index list per source gate. -/
def gateIndexRecords {n m : ℕ}
    (C : PureCircuit n m) : List (List ℕ) :=
  List.ofFn fun g : Fin m =>
    thresholdGateNumericFormula g (C.gate g)

/-- The flat gate-record list is exactly the public codec's gate table. -/
theorem bitWords_gateTable_eq_flatten
    (n m : ℕ) (gate : Fin m → PureGate n) :
    bitWords (pureGateTableBits n m gate) =
      (List.ofFn fun g : Fin m =>
        bitWords (pureGateBits (gate g))).flatten := by
  induction m with
  | zero =>
      simp [pureGateTableBits, bitWords]
  | succ m ih =>
      have hgate : gate =
          Fin.cons (gate 0) (Fin.tail gate) := by
        exact (Fin.cons_self_tail gate).symm
      rw [hgate]
      simp [pureGateTableBits, bitWords, List.map_append, List.flatten_cons]
      simpa [bitWords, Fin.tail] using ih (Fin.tail gate)

/-- The source tape after its two dimension fields is the flattening
of precisely the gate records used by the loop. -/
theorem bitWords_pureGateTableBits_eq_records
    {n m : ℕ} (C : PureCircuit n m) :
    bitWords (pureGateTableBits n m C.gate) =
      (gateRecordWords C).flatten := by
  exact bitWords_gateTable_eq_flatten n m C.gate

/-- The ordered numeric record list flattens to the exact sparse graph
positions already used by the marker theorem. -/
theorem gateIndexRecords_flatten
    {n m : ℕ} (C : PureCircuit n m) :
    (gateIndexRecords C).flatten =
      thresholdCircuitEdgeIndexList C := by
  rw [thresholdCircuitEdgeIndexList_eq_numeric]
  simpa [gateIndexRecords, List.ofFn_eq_map,
    List.flatMap]

/-- Both gate lists have exactly one record per gate. -/
theorem gateRecordWords_length
    {n m : ℕ} (C : PureCircuit n m) :
    (gateRecordWords C).length = m := by
  simp [gateRecordWords]

theorem gateIndexRecords_length
    {n m : ℕ} (C : PureCircuit n m) :
    (gateIndexRecords C).length = m := by
  simp [gateIndexRecords]

/-- The `k`-th input and output records correspond to the same source
gate. -/
theorem gateRecords_at
    {n m : ℕ} (C : PureCircuit n m)
    (k : Fin m) :
    (gateRecordWords C)[k.val]'(by
      simpa [gateRecordWords_length] using k.isLt) =
        bitWords (pureGateBits (C.gate k)) ∧
    (gateIndexRecords C)[k.val]'(by
      simpa [gateIndexRecords_length] using k.isLt) =
        thresholdGateNumericFormula k (C.gate k) := by
  simp [gateRecordWords, gateIndexRecords]

end CircuitGateTableLists
end FairDivision.FE.Hardness
