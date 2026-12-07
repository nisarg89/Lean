import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWord

/-!
# One fixed width for all nested Kuhn states

A nested-state word needs one source bit, a dimension tag, and a payload
large enough for any cell dimension at most `n`. This module supplies the
uniform width arithmetic. It does not yet construct the tagged encoder or
prove a polynomial-time parser.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Width reserved for a source flag, dimension tag, and the largest possible
cell payload. Unused payload bits of lower-dimensional cells will be padded. -/
def kuhnNestedWordBits (n q : ℕ) : ℕ :=
  1 + Nat.size n + ((n + 1) * Nat.size q + n * Nat.size n)

/-- Even the zero-dimensional input has a nonempty fixed-width word. -/
theorem kuhnNestedWordBits_pos (n q : ℕ) : 0 < kuhnNestedWordBits n q := by
  unfold kuhnNestedWordBits
  omega

/-- The payload of every dimension-tagged cell fits inside the common width. -/
theorem kuhnCellWordBits_le_nested {n q : ℕ} (j : Fin n) :
    kuhnCellWordBits (j.val + 1) q ≤
      (n + 1) * Nat.size q + n * Nat.size n := by
  have hj : j.val + 1 ≤ n := by omega
  have hb : (j.val + 2) * Nat.size q ≤ (n + 1) * Nat.size q :=
    Nat.mul_le_mul_right _ (by omega)
  have hsize : Nat.size (j.val + 1) ≤ Nat.size n := Nat.size_le_size hj
  have hp₁ : (j.val + 1) * Nat.size (j.val + 1) ≤
      (j.val + 1) * Nat.size n := Nat.mul_le_mul_left _ hsize
  have hp₂ : (j.val + 1) * Nat.size n ≤ n * Nat.size n :=
    Nat.mul_le_mul_right _ hj
  unfold kuhnCellWordBits
  rw [show (j.val + 1) + 1 = j.val + 2 by omega]
  omega

/-- Every cell payload also fits in the full tagged-state word. -/
theorem kuhnCellWordBits_le_nestedWordBits {n q : ℕ} (j : Fin n) :
    kuhnCellWordBits (j.val + 1) q ≤ kuhnNestedWordBits n q := by
  have h := kuhnCellWordBits_le_nested (q := q) j
  unfold kuhnNestedWordBits
  omega

end FairDivision.FE
