import FairDivision.Topology.TriangularHats
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Floor candidates and the total hat mass in one unit square. -/

set_option autoImplicit false

namespace FairDivision.Topology.TriangularHats.GridArithmetic

open FairDivision.Topology.TriangularHats

theorem nat_candidates_of_close {x : ℝ} (hx : 0 ≤ x) (z : ℕ) (close : |x - (z : ℝ)| < 1) :
    z = ⌊x⌋₊ ∨ z = ⌊x⌋₊ + 1 := by
  have floorLE := Nat.floor_le hx
  have ltNext := Nat.lt_floor_add_one x
  have closeSides := abs_lt.mp close
  have minZ : ⌊x⌋₊ ≤ z := by
    by_contra! low
    have castLow : (z : ℝ) + 1 ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt low
    linarith [closeSides.2]
  have maxZ : z ≤ ⌊x⌋₊ + 1 := by
    by_contra! high
    have castHigh : (⌊x⌋₊ : ℝ) + 2 ≤ (z : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt high
    linarith [closeSides.1]
  omega

theorem planar_corners_total {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    planarHat x y 0 0 + planarHat x y 1 0 + planarHat x y 0 1 + planarHat x y 1 1 = 1 ∧
    (planarHat x y 0 0 = 0 ∨ planarHat x y 1 1 = 0) := by
  obtain ⟨p00, p10, p01, p11⟩ := planarHat_corners hx hy
  rw [p00, p10, p01, p11]
  rcases le_total (x + y) 1 with below | above
  · rw [max_eq_right (by linarith : 0 ≤ 1 - x - y),
      min_eq_left (by linarith : x ≤ 1 - y), min_eq_right (by linarith : y ≤ 1 - x),
      max_eq_left (by linarith : x + y - 1 ≤ 0)]
    exact ⟨by ring, Or.inr rfl⟩
  · rw [max_eq_left (by linarith : 1 - x - y ≤ 0),
      min_eq_right (by linarith : 1 - y ≤ x), min_eq_left (by linarith : 1 - x ≤ y),
      max_eq_right (by linarith : 0 ≤ x + y - 1)]
    exact ⟨by ring, Or.inl rfl⟩


end FairDivision.Topology.TriangularHats.GridArithmetic
