import FairDivision.Definitions
import Mathlib

/-!
# A finite allocation output code

An agent index is written in unary as that many `true` bits followed by
`false`. Concatenating one code per item gives a concrete output string.
Unary indices are sufficient here: the valuation table already has one entry
per agent-item pair, so this output has polynomial length in the input size.
A decoding theorem and machine-time implementation are separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Self-delimiting unary code for an agent index. -/
def ownerBits {n : ℕ} (i : Fin n) : List Bool :=
  List.replicate i.val true ++ [false]

@[simp] theorem ownerBits_length {n : ℕ} (i : Fin n) :
    (ownerBits i).length = i.val + 1 := by
  simp [ownerBits]

/-- Row-major output code, one owner index for each item. -/
def allocationBits {n m : ℕ} (A : Allocation n m) : List Bool :=
  (List.ofFn fun g : Fin m => ownerBits (A g)).flatten

/-- The sum of the lengths of the item-owner codes. -/
def allocationBitCost {n m : ℕ} (A : Allocation n m) : ℕ :=
  ∑ g : Fin m, ((A g).val + 1)

/-- The cost expression is exactly the length of the concrete bit string. -/
theorem allocationBits_length_eq {n m : ℕ} (A : Allocation n m) :
    (allocationBits A).length = allocationBitCost A := by
  simp [allocationBits, allocationBitCost, List.length_flatten, List.sum_ofFn]

/-- The output code uses at most `n*m` bits. -/
theorem allocationBitCost_le {n m : ℕ} (A : Allocation n m) :
    allocationBitCost A ≤ n * m := by
  classical
  unfold allocationBitCost
  calc
    (∑ g : Fin m, ((A g).val + 1)) ≤ ∑ _g : Fin m, n := by
      apply Finset.sum_le_sum
      intro g _
      exact (A g).isLt
    _ = n * m := by simp [mul_comm]

end FairDivision.FE
