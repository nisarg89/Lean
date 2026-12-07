import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdNumericFields
import Mathlib.Tactic

/-!
# Row-base arithmetic for the threshold-cell operand machine

The physical machine keeps the current and previous row bases and the
doubled threshold in registers. These equalities show that its three
small arithmetic expressions are the exact typed Boolean-gate
operands.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdInteriorNumbers

open StrongSpernerUnaryThresholdNumericFields

def thresholdPreviousRowBase (M k : ℕ) : ℕ :=
  M + 2 * (M + 1) * (k - 1)

def thresholdCurrentRowBase (M k : ℕ) : ℕ :=
  M + 2 * (M + 1) * k

theorem thresholdCellTriple_constant
    (M k r slot : ℕ)
    (hconst : k = 0 ∨ r = 0 ∨ k < r) :
    (thresholdCellTriple M k r slot).2 =
      (0, 0) := by
  rcases hconst with hk | hr | hlarge
  · simp [thresholdCellTriple, hk]
  · by_cases hk : k = 0
    · simp [thresholdCellTriple, hk]
    · simp [thresholdCellTriple, hk, hr]
  · by_cases hk : k = 0
    · simp [thresholdCellTriple, hk]
    · by_cases hr : r = 0
      · omega
      · simp [thresholdCellTriple,
          hk, hr, hlarge]

theorem thresholdCellTriple_and
    (M k r : ℕ)
    (hk : 0 < k) (hr : 0 < r)
    (hinside : r ≤ k) :
    thresholdCellTriple M k r 0 =
      (4,
        thresholdPreviousRowBase M k + 2 * r - 1,
        k - 1) := by
  have hsub : r - 1 + 1 = r := by omega
  have hprev : (2 * M + 2) * (k - 1) = 2 * ((M + 1) * (k - 1)) := by ring
  simp [thresholdCellTriple,
    thresholdPreviousRowBase, Nat.mul_add, Nat.mul_assoc,
    Nat.ne_of_gt hk, Nat.ne_of_gt hr,
    Nat.not_lt.mpr hinside] <;> omega

theorem thresholdCellTriple_or
    (M k r slot : ℕ)
    (hk : 0 < k) (hr : 0 < r)
    (hinside : r ≤ k) (hslot : slot ≠ 0) :
    thresholdCellTriple M k r slot =
      (5,
        thresholdPreviousRowBase M k + 2 * r + 1,
        thresholdCurrentRowBase M k + 2 * r) := by
  have hprev : (2 * M + 2) * (k - 1) = 2 * ((M + 1) * (k - 1)) := by ring
  have hcurrent : (2 * M + 2) * k = 2 * ((M + 1) * k) := by ring
  simp [thresholdCellTriple,
    thresholdPreviousRowBase,
    thresholdCurrentRowBase, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc,
    Nat.ne_of_gt hk, Nat.ne_of_gt hr,
    Nat.not_lt.mpr hinside, hslot] <;> omega

/-- The current cell's AND slot is exactly `rowBase + 2r`. -/
theorem thresholdCellAndAddress
    {M : ℕ} (k r : Fin (M + 1)) :
    (unaryThresholdCellGate k r 0).val =
      thresholdCurrentRowBase M k.val +
        2 * r.val := by
  rw [StrongSpernerUnaryGateNumeric.unaryThresholdCellGate_numeric]
  simp [thresholdCurrentRowBase]
  ring

end StrongSpernerUnaryThresholdInteriorNumbers
end FairDivision.FE.Hardness
