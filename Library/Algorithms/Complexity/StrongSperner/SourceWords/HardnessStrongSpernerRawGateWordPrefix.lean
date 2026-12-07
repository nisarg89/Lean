import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryInputCodec
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM
import Mathlib.Tactic

/-!
# Exact source suffix at a Boolean-gate address

The physical source reader uses one fixed gate command at every address.
These elementary list facts identify the word before and after that
command with the ordered public StrongSperner encoding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateWordPrefix

open StrongSpernerUnaryInputCodec
open LiteralBitEmitterRAM

/-- Individual records, in physical gate-address order. -/
def rawGateRecords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List (List ℕ) :=
  List.ofFn fun i : Fin gates =>
    bitWords (boolGateBits (C.circuit.gate i))

/-- The suffix of records not yet read by the gate cursor. -/
def unreadRawGateWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (k : ℕ) : List ℕ :=
  ((rawGateRecords C).drop k).flatten

theorem rawGateRecords_length {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    (rawGateRecords C).length = gates := by
  simp [rawGateRecords]

theorem unreadRawGateWords_step {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (k : ℕ) (hk : k < gates) :
    unreadRawGateWords C k =
      bitWords (boolGateBits (C.circuit.gate ⟨k, hk⟩)) ++
        unreadRawGateWords C (k + 1) := by
  unfold unreadRawGateWords
  rw [← List.cons_getElem_drop_succ
    (l := rawGateRecords C) (n := k)
    (h := by simpa only [rawGateRecords_length] using hk)]
  simp [rawGateRecords]

theorem unreadRawGateWords_finish {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    unreadRawGateWords C gates = [] := by
  have hDrop : (rawGateRecords C).drop gates = [] :=
    List.drop_eq_nil_of_le (rawGateRecords_length C).le
  simp only [unreadRawGateWords, hDrop, List.flatten_nil]

/-- `List.ofFn` and the recursive public table encoder give the same
ordered sequence. The fixed total gate-address space is retained when
the recursive count decreases. -/
theorem boolGatePrefixBits_eq_flatten
    (inputs total count : ℕ)
    (table : Fin count →
      FairDivision.FE.BoolGate inputs total) :
    bitWords (boolGatePrefixBits inputs total count table) =
      (List.ofFn fun i : Fin count =>
        bitWords (boolGateBits (table i))).flatten := by
  induction count with
  | zero =>
      simp [boolGatePrefixBits, bitWords]
  | succ k ih =>
      rw [boolGatePrefixBits, List.ofFn_succ]
      simpa only [bitWords, List.map_append, List.flatten_cons, Fin.tail] using
        congrArg (fun rest => bitWords (boolGateBits (table 0)) ++ rest)
          (ih (Fin.tail table))

theorem unreadRawGateWords_zero {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    unreadRawGateWords C 0 =
      bitWords (boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate) := by
  simpa [unreadRawGateWords, rawGateRecords,
    boolGateTableBits] using
    (boolGatePrefixBits_eq_flatten
      (N * Nat.size M) gates gates C.circuit.gate).symm

/-- Every unread suffix is no longer than the complete table word. -/
theorem unreadRawGateWords_length_le {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) (k : ℕ) :
    (unreadRawGateWords C k).length ≤
      (bitWords (boolGateTableBits
        (N * Nat.size M) gates C.circuit.gate)).length := by
  rw [← unreadRawGateWords_zero]
  simp only [unreadRawGateWords, List.drop_zero]
  have hsplit := congrArg (fun records : List (List ℕ) => records.flatten)
    (List.take_append_drop k (rawGateRecords C))
  rw [List.flatten_append] at hsplit
  rw [← hsplit, List.length_append]
  omega


end StrongSpernerRawGateWordPrefix
end FairDivision.FE.Hardness
