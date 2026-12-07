import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitInputCapArithmetic
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGatePrefixBounds
import Mathlib.Tactic

/-!
# Uniform source-suffix and field bounds for the guarded gate loop

A gate cursor only drops complete earlier gate records. Every unread
suffix therefore fits inside the original source-word allowance.
The input-derived cap fits every genuine wire field when the declared
wire count passes the early size guard. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateInputBounds

open CircuitGatePrefix
open CircuitGateTableLists
open CircuitInputCapArithmetic
open CircuitCappedBinaryLoopRAM
open LiteralBitEmitterRAM

/-- The flattened unread gate suffix never exceeds the whole public
gate table. -/
theorem unreadGateWords_length_le_initial
    {n m : ℕ} (C : PureCircuit n m)
    (k : ℕ) :
    (unreadGateWords C k).length ≤
      (bitWords
        (pureGateTableBits n m C.gate)).length := by
  have hsplit :=
    List.take_append_drop k
      (gateRecordWords C)
  have hflat :=
    congrArg List.flatten hsplit
  rw [List.flatten_append] at hflat
  rw [bitWords_pureGateTableBits_eq_records]
  have hlen := congrArg List.length hflat
  simp only [List.length_append] at hlen
  unfold unreadGateWords
  omega

/-- The current record plus all later records also fits the original
public source-word length. -/
theorem unreadGateRecord_length_lt_bound
    {n m B : ℕ} (C : PureCircuit n m)
    (k : ℕ) (hk : k < m)
    (tail : List ℕ)
    (hfull :
      (bitWords
        (pureGateTableBits n m C.gate) ++
          tail).length < B) :
    (bitWords
        (pureGateBits (C.gate ⟨k, hk⟩)) ++
      (unreadGateWords C (k + 1) ++
        tail)).length < B := by
  rw [← List.append_assoc, ← unreadGateWords_step C k hk]
  have hsuffix :=
    unreadGateWords_length_le_initial C k
  simp only [List.length_append] at hfull ⊢
  omega

/-- Every wire index is below the declared wire count, so the same
input-derived cap fits each canonical wire field. -/
theorem allWireFields_capFit
    (n L : ℕ)
    (hn : n ≤ 2 * L)
    (k : ℕ) (hk : k < n) :
    AllHeaderPlacesBelowCap
      (4 * (L + 1))
      ⟨0, 1, false, false⟩
      (Computability.encodeNat k) := by
  apply encodedHeader_capFit_of_dimension
  omega

/-- A quadratic source-word budget bounds every genuine wire's
binary scan. -/
theorem allWireFields_binaryBound
    (n L B : ℕ)
    (hn : n ≤ 2 * L)
    (hB : 16 * (L + 1) ^ 2 < B)
    (k : ℕ) (hk : k < n) :
    2 ^ (Nat.size k + 1) < B := by
  exact encodedHeader_wordWidth_of_dimension k L B (by omega) hB

end CircuitSafeGateInputBounds
end FairDivision.FE.Hardness
