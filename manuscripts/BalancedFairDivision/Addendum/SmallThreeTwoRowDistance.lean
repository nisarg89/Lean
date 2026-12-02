import BalancedFairDivision.Addendum.SmallThreeHatGeometry

/-! The grid distance on two varying rows is the norm of a triangular mesh. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeTwoRowDistance

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeHatGeometry
open scoped BigOperators

def rowDifference (x y : Vertex 3 → ℝ) (s : Fin 3) (stop : Prefix) : ℝ :=
  rowPrefix x s stop - rowPrefix y s stop

theorem gridDistance_pair (x y : Vertex 3 → ℝ) {u v : Fin 3} (different : u ≠ v) (a b : ℝ)
    (columns : ∀ c, |x c - y c| ≤ max |a| |b|)
    (outside : ∀ s, s ≠ u → s ≠ v → ∀ stop, rowDifference x y s stop = 0)
    (uValues : ∀ stop, rowDifference x y u stop = 0 ∨ rowDifference x y u stop = a)
    (vValues : ∀ stop, rowDifference x y v stop = 0 ∨ rowDifference x y v stop = b)
    (uAttains : ∃ stop, rowDifference x y u stop = a)
    (vAttains : ∃ stop, rowDifference x y v stop = b) :
    gridDistance x y = max (max |a| |b|) |a + b| := by
  let prefixSum (cuts : Fin 3 → Prefix) := ∑ s, rowDifference x y s (cuts s)
  have collapse (cuts : Fin 3 → Prefix) : prefixSum cuts =
      rowDifference x y u (cuts u) + rowDifference x y v (cuts v) := by
    calc
      prefixSum cuts = ∑ s ∈ ({u, v} : Finset (Fin 3)), rowDifference x y s (cuts s) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hs
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        exact outside s hs.1 hs.2 (cuts s)
      _ = _ := by simp [different]
  have zeroPrefix (s : Fin 3) : rowDifference x y s 0 = 0 := by
    simp [rowDifference, rowPrefix]
  have pairBound (first second : Prefix) :
      |rowDifference x y u first + rowDifference x y v second| ≤ gridDistance x y := by
    let cuts (s : Fin 3) := if s = u then first else if s = v then second else 0
    have h : |prefixSum cuts| ≤ gridDistance x y := by
      unfold gridDistance
      exact (Finset.le_sup' (fun choice => |prefixSum choice|) (Finset.mem_univ cuts)).trans
        (le_max_right _ _)
    rw [collapse] at h
    simpa [cuts, different.symm] using h
  refine le_antisymm ?_ ?_
  · unfold gridDistance
    apply max_le
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
      intro c _
      exact (columns c).trans (le_max_left _ _)
    · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_
      intro cuts _
      change |prefixSum cuts| ≤ max (max |a| |b|) |a + b|
      rw [collapse]
      rcases uValues (cuts u) with zeroU | activeU <;>
        rcases vValues (cuts v) with zeroV | activeV
      · rw [zeroU, zeroV, zero_add, abs_zero]
        exact (abs_nonneg a).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [zeroU, activeV, zero_add]
        exact (le_max_right _ _).trans (le_max_left _ _)
      · rw [activeU, zeroV, add_zero]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · rw [activeU, activeV]
        exact le_max_right _ _
  · obtain ⟨first, activeU⟩ := uAttains
    obtain ⟨second, activeV⟩ := vAttains
    apply max_le
    · apply max_le
      · simpa only [activeU, zeroPrefix, add_zero] using pairBound first 0
      · simpa only [activeV, zeroPrefix, zero_add] using pairBound 0 second
    · simpa only [activeU, activeV] using pairBound first second


end FairDivision.BF.Addendum.SmallThreeTwoRowDistance
