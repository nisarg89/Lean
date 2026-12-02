import BalancedFairDivision.Addendum.SmallThreeGridRows
import BalancedFairDivision.Addendum.SmallThreeSparseRow
import BalancedFairDivision.Addendum.SmallThreeTwoRowDistance

/-! Evaluate the grid norm for two supported slot assignments. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeSparseDistance

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeGridRows SmallThreeHatGeometry
open SmallThreeSparseRow SmallThreeTwoRowDistance
open scoped BigOperators

theorem gridDistance_supported {x : slice 3} (R : RowCoordinates x) {u v : Fin 3}
    (different : u ≠ v) (others : ∀ s, s ≠ u → s ≠ v → R.first s = R.last s)
    (f g : Vertex 3 → ℝ) (totals : ∀ s, (∑ c : Slot 3, f (s, c)) = ∑ c : Slot 3, g (s, c))
    (outside : ∀ s c, c ≠ R.first s → c ≠ R.last s → f (s, c) = g (s, c)) :
    gridDistance f g =
      let a := f (u, R.first u) - g (u, R.first u)
      let b := f (v, R.first v) - g (v, R.first v)
      max (max |a| |b|) |a + b| := by
  let d (s : Fin 3) (c : Slot 3) := f (s, c) - g (s, c)
  have totalZero (s : Fin 3) : ∑ c : Slot 3, d s c = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib, totals s, sub_self]
  have absent (s : Fin 3) (c : Slot 3) (one : c ≠ R.first s) (two : c ≠ R.last s) : d s c = 0 :=
    sub_eq_zero.mpr (outside s c one two)
  have singleZero (s : Fin 3) (same : R.first s = R.last s) : d s (R.first s) = 0 := by
    calc
      d s (R.first s) = ∑ c : Slot 3, d s c := by
        symm
        apply Finset.sum_eq_single (R.first s)
        · intro c _ hc
          exact absent s c hc (by rwa [← same])
        · simp
      _ = 0 := totalZero s
  have row (s : Fin 3) := sparseRow_prefix (R.ordered s) (d s) (totalZero s) (absent s)
  have rowAt (s : Fin 3) (stop : Prefix) : rowDifference f g s stop =
      if (R.first s).val < stop.val ∧ stop.val ≤ (R.last s).val then d s (R.first s) else 0 := by
    calc
      rowDifference f g s stop = ∑ c : Slot 3, if c.val < stop.val then d s c else 0 := by
        unfold rowDifference rowPrefix
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        split_ifs <;> simp [d]
      _ = _ := (row s).1 stop
  have attained (s : Fin 3) : ∃ stop : Prefix, rowDifference f g s stop = d s (R.first s) := by
    by_cases same : R.first s = R.last s
    · refine ⟨0, ?_⟩
      simp only [rowAt, singleZero s same, ite_self]
    · have firstBefore : R.first s < R.last s := lt_of_le_of_ne (R.ordered s) same
      have lt : (R.first s).val < (R.last s).val := firstBefore
      let stop : Prefix := ⟨(R.first s).val + 1, by have := (R.first s).isLt; omega⟩
      exact ⟨stop, (rowAt s stop).trans (ite_eq_left ⟨Nat.lt_succ_self _, Nat.succ_le_of_lt lt⟩)⟩
  have values (s : Fin 3) (stop : Prefix) :
      rowDifference f g s stop = 0 ∨ rowDifference f g s stop = d s (R.first s) := by
    rw [rowAt]
    split_ifs
    · right; rfl
    · left; rfl
  apply gridDistance_pair f g different (d u (R.first u)) (d v (R.first v))
  · rintro ⟨s, c⟩
    refine ((row s).2 c).trans ?_
    by_cases isU : s = u
    · subst s
      exact le_max_left _ _
    · by_cases isV : s = v
      · subst s
        exact le_max_right _ _
      · rw [singleZero s (others s isU isV), abs_zero]
        exact (abs_nonneg _).trans (le_max_left _ _)
  · intro s isU isV stop
    simp only [rowAt, singleZero s (others s isU isV), ite_self]
  · exact values u
  · exact values v
  · exact attained u
  · exact attained v


end FairDivision.BF.Addendum.SmallThreeSparseDistance
