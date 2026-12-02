import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The hat weights of a unit square split along its decreasing diagonal. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreePlanarHats

def planarHat (x y i j : ℝ) : ℝ :=
  max 0 (1 - max (max |x - i| |y - j|) |(x - i) + (y - j)|)

theorem planarHat_corners {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    planarHat x y 0 0 = max 0 (1 - x - y) ∧
    planarHat x y 1 0 = min x (1 - y) ∧
    planarHat x y 0 1 = min (1 - x) y ∧
    planarHat x y 1 1 = max 0 (x + y - 1) := by
  have xPast : |x - 1| = 1 - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  have yPast : |y - 1| = 1 - y := by
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
    ring
  have nonnegX : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have nonnegY : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [planarHat, sub_zero, abs_of_nonneg hx.1, abs_of_nonneg hy.1,
      abs_of_nonneg (add_nonneg hx.1 hy.1)]
    rw [max_eq_right (max_le (le_add_of_nonneg_right hy.1) (le_add_of_nonneg_left hx.1))]
    congr 1
    ring
  · have sumBound : |x - 1 + y| ≤ max (1 - x) y := by
      apply abs_le.mpr
      have after := le_max_left (1 - x) y
      have before := le_max_right (1 - x) y
      constructor <;> linarith [hx.2, hy.1]
    simp only [planarHat, sub_zero, xPast, abs_of_nonneg hy.1, max_eq_left sumBound]
    rcases le_total y (1 - x) with first | second
    · rw [max_eq_left first, min_eq_left (by linarith)]
      have eq : 1 - (1 - x) = x := by ring
      rw [eq, max_eq_right hx.1]
    · rw [max_eq_right second, min_eq_right (by linarith), max_eq_right nonnegY]
  · have sumBound : |x + (y - 1)| ≤ max x (1 - y) := by
      apply abs_le.mpr
      have after := le_max_left x (1 - y)
      have before := le_max_right x (1 - y)
      constructor <;> linarith [hx.1, hy.2]
    simp only [planarHat, sub_zero, yPast, abs_of_nonneg hx.1, max_eq_left sumBound]
    rcases le_total x (1 - y) with first | second
    · rw [max_eq_right first, min_eq_right (by linarith)]
      have eq : 1 - (1 - y) = y := by ring
      rw [eq, max_eq_right hy.1]
    · rw [max_eq_left second, min_eq_left (by linarith), max_eq_right nonnegX]
  · have last : |x - 1 + (y - 1)| = (1 - x) + (1 - y) := by
      rw [abs_of_nonpos (by linarith [hx.2, hy.2])]
      ring
    simp only [planarHat, xPast, yPast, last]
    rw [max_eq_right (max_le (le_add_of_nonneg_right nonnegY) (le_add_of_nonneg_left nonnegX))]
    congr 1
    ring


end FairDivision.BF.Addendum.SmallThreePlanarHats
