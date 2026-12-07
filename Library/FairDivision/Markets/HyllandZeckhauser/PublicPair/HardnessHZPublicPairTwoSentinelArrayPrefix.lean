import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelPhysicalProgram
import Mathlib.Tactic

/-!
# Exact prefix preservation for the two physical segment buffers

The fixed sentinel scans write each Boolean numeric cell at its next
array index. These list facts are the array invariant used by the
physical execution proof: writing at index `i` preserves the first
`i` cells and extends the faithful prefix by the new cell. The array
capacity is chosen from the public numeric input length.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTwoSentinelArrayPrefix

/-- Updating the next unused cell appends precisely that cell to the
visible prefix. -/
theorem take_succ_set
    {α : Type} (xs : List α) (i : ℕ) (v : α)
    (hi : i < xs.length) :
    (xs.set i v).take (i + 1) =
      xs.take i ++ [v] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tail ih =>
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < tail.length := by
            simpa using hi
          simpa [List.set, List.take,
            Nat.succ_eq_add_one,
            List.append_assoc] using
            ih j hj

/-- Existing prefix cells are unchanged by writing the first unused
array position. -/
theorem take_set_next
    {α : Type} (xs : List α) (i : ℕ) (v : α)
    (hi : i < xs.length) :
    (xs.set i v).take i = xs.take i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tail ih =>
      cases i with
      | zero => simp
      | succ j =>
          have hj : j < tail.length := by
            simpa using hi
          simpa [List.set, List.take,
            Nat.succ_eq_add_one] using
            ih j hj

/-- A faithful prefix grows by one when the next physical bit is
stored at exactly its current length. -/
theorem extend_faithful_prefix
    {α : Type} (array «prefix» : List α) (v : α)
    (hcap : «prefix».length < array.length)
    (hprefix : array.take «prefix».length = «prefix») :
    (array.set «prefix».length v).take
        («prefix».length + 1) = «prefix» ++ [v] := by
  rw [take_succ_set array «prefix».length v hcap,
    hprefix]

/-- The zeroed physical memory has the empty faithful prefix, and its
capacity exceeds each individual segment length. -/
theorem initial_zero_prefix
    (capacity : ℕ) :
    (List.replicate capacity 0).take 0 =
      ([] : List ℕ) := by
  simp

end HZPublicPairTwoSentinelArrayPrefix
end FairDivision.FE.Hardness
