import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawOutputRAM
import Mathlib.Tactic

/-!
# Exact unread suffix of the public output-gate address table

The N output addresses are unary fields in address order. This module
gives the cursor invariant for their physical scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawOutputWordPrefix

open LiteralBitEmitterRAM StrongSpernerUnaryInputCodec

def rawOutputRecords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) : List (List ℕ) :=
  (List.ofFn C.circuit.output).map
    (fun address => bitWords (unaryFinBits address))

def unreadRawOutputWords {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (k : ℕ) : List ℕ :=
  ((rawOutputRecords C).drop k).flatten

theorem rawOutputRecords_length {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    (rawOutputRecords C).length = N := by
  simp [rawOutputRecords]

theorem unreadRawOutputWords_step {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (k : ℕ) (hk : k < N) :
    unreadRawOutputWords C k =
      bitWords (unaryFinBits
        (C.circuit.output ⟨k, hk⟩)) ++
        unreadRawOutputWords C (k + 1) := by
  unfold unreadRawOutputWords
  rw [← List.cons_getElem_drop_succ
    (l := rawOutputRecords C) (n := k)
    (h := by simpa only [rawOutputRecords_length] using hk)]
  simp [rawOutputRecords]

theorem unreadRawOutputWords_finish {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    unreadRawOutputWords C N = [] := by
  have hDrop : (rawOutputRecords C).drop N = [] :=
    List.drop_eq_nil_of_le (rawOutputRecords_length C).le
  simp only [unreadRawOutputWords, hDrop, List.flatten_nil]

private theorem bitWords_flatMap_unaryFinBits
    {gates : ℕ} (xs : List (Fin gates)) :
    bitWords (xs.flatMap unaryFinBits) =
      (xs.map (fun address =>
        bitWords (unaryFinBits address))).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simpa only [List.flatMap_cons, bitWords, List.map_append,
        List.map_cons, List.flatten_cons] using
        congrArg (fun rest => bitWords (unaryFinBits x) ++ rest) ih

theorem unreadRawOutputWords_zero {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates) :
    unreadRawOutputWords C 0 =
      bitWords (boolOutputBits N gates C.circuit.output) := by
  simpa [unreadRawOutputWords, rawOutputRecords,
    boolOutputBits] using
    (bitWords_flatMap_unaryFinBits
      (List.ofFn C.circuit.output)).symm

end StrongSpernerRawOutputWordPrefix
end FairDivision.FE.Hardness
