import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTableLists
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleTrace
import Mathlib.Tactic

/-!
# Prefix and suffix algebra for the physical gate loop

At cursor `k`, the input tape contains the flattened gate records from
`k` onward and the index array contains the flattened numeric gadget
records before `k`. These identities isolate the list bookkeeping from
the loop's RAM arithmetic.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGatePrefix

open CircuitGateTableLists CircuitGateScheduleRAM

/-- Unread canonical gate records at gate cursor `k`. -/
def unreadGateWords {n m : ℕ}
    (C : PureCircuit n m) (k : ℕ) : List ℕ :=
  ((gateRecordWords C).drop k).flatten

/-- Numeric gadget indices generated before gate cursor `k`. -/
def generatedEdgePrefix {n m : ℕ}
    (C : PureCircuit n m) (k : ℕ) : List ℕ :=
  ((gateIndexRecords C).take k).flatten

/-- The beginning of the gate tape is the public table codec. -/
theorem unreadGateWords_zero
    {n m : ℕ} (C : PureCircuit n m) :
    unreadGateWords C 0 =
      LiteralBitEmitterRAM.bitWords
        (pureGateTableBits n m C.gate) := by
  simp [unreadGateWords,
    bitWords_pureGateTableBits_eq_records]

/-- The input suffix exposes exactly the current gate record. -/
theorem unreadGateWords_step
    {n m : ℕ} (C : PureCircuit n m)
    (k : ℕ) (hk : k < m) :
    unreadGateWords C k =
      LiteralBitEmitterRAM.bitWords
        (pureGateBits (C.gate ⟨k, hk⟩)) ++
          unreadGateWords C (k + 1) := by
  unfold unreadGateWords
  have hlen : k < (gateRecordWords C).length := by
    simpa [gateRecordWords_length] using hk
  rw [← List.cons_getElem_drop_succ
    (l := gateRecordWords C) (n := k) (h := hlen)]
  simp only [List.flatten_cons]
  rw [(gateRecords_at C ⟨k, hk⟩).1]

/-- The numeric edge prefix extends by precisely the current gate's
five-, six-, or seven-position list. -/
theorem generatedEdgePrefix_step
    {n m : ℕ} (C : PureCircuit n m)
    (k : ℕ) (hk : k < m) :
    generatedEdgePrefix C (k + 1) =
      generatedEdgePrefix C k ++
        thresholdGateNumericFormula
          ⟨k, hk⟩ (C.gate ⟨k, hk⟩) := by
  unfold generatedEdgePrefix
  have hlen : k < (gateIndexRecords C).length := by
    simpa [gateIndexRecords_length] using hk
  rw [List.take_succ_eq_append_getElem hlen,
    List.flatten_append]
  simpa using (gateRecords_at C ⟨k, hk⟩).2

/-- At the final gate, the generated prefix is the full exact marker
index list. -/
theorem generatedEdgePrefix_finish
    {n m : ℕ} (C : PureCircuit n m) :
    generatedEdgePrefix C m =
      thresholdCircuitEdgeIndexList C := by
  simp [generatedEdgePrefix, gateIndexRecords_length,
    List.take_of_length_le (show (gateIndexRecords C).length ≤ m by
      rw [gateIndexRecords_length]), gateIndexRecords_flatten]

/-- No gate records remain after the final cursor. -/
theorem unreadGateWords_finish
    {n m : ℕ} (C : PureCircuit n m) :
    unreadGateWords C m = [] := by
  have hLength : (gateRecordWords C).length ≤ m := by rw [gateRecordWords_length]
  simp [unreadGateWords, List.drop_eq_nil_of_le hLength]

/-- Successive index-array writes combine into one write of the
concatenated numeric prefix. -/
theorem fillIndexSuffix_append
    (arr : List ℕ) (i : ℕ)
    (left right : List ℕ) :
    fillIndexSuffix arr i (left ++ right) =
      fillIndexSuffix
        (fillIndexSuffix arr i left)
        (i + left.length) right := by
  induction left generalizing arr i with
  | nil => simp [fillIndexSuffix]
  | cons p rest ih =>
      simp only [List.cons_append, fillIndexSuffix,
        List.length_cons]
      rw [ih]
      congr 1
      omega

/-- Appending a current gate record to the generated prefix is exactly
the array state produced by the one-gate writer. -/
theorem fillIndexSuffix_gateStep
    {n m : ℕ} (C : PureCircuit n m)
    (k : ℕ) (hk : k < m) (arr : List ℕ) :
    fillIndexSuffix arr 0
      (generatedEdgePrefix C (k + 1)) =
    fillIndexSuffix
      (fillIndexSuffix arr 0
        (generatedEdgePrefix C k))
      (generatedEdgePrefix C k).length
      (thresholdGateNumericFormula
        ⟨k, hk⟩ (C.gate ⟨k, hk⟩)) := by
  rw [generatedEdgePrefix_step C k hk,
    fillIndexSuffix_append]
  simp

end CircuitGatePrefix
end FairDivision.FE.Hardness
