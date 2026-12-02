import BalancedFairDivision.Addendum.SmallThreeGridModel
import Mathlib.Tactic.Linarith

/-! Prefixes of a difference row with at most two nonzero slots. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeSparseRow

open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel
open scoped BigOperators

theorem sparseRow_prefix {lo hi : Slot 3} (ordered : lo ≤ hi)
    (d : Slot 3 → ℝ) (total : (∑ c, d c) = 0)
    (supported : ∀ c, c ≠ lo → c ≠ hi → d c = 0) :
    (∀ stop : Prefix, (∑ c : Slot 3, if c.val < stop.val then d c else 0) =
      if lo.val < stop.val ∧ stop.val ≤ hi.val then d lo else 0) ∧
    ∀ c, |d c| ≤ |d lo| := by
  by_cases same : lo = hi
  · subst hi
    have first : d lo = 0 := by
      calc
        d lo = ∑ c, d c := (Finset.sum_eq_single lo
          (fun c _ h => supported c h h) (by simp)).symm
        _ = 0 := total
    have allZero (c : Slot 3) : d c = 0 := by
      by_cases eq : c = lo
      · simpa only [eq] using first
      · exact supported c eq eq
    constructor <;> intro a <;> simp [allZero]
  · have pairSum (f : Slot 3 → ℝ) (zero : ∀ c, c ≠ lo → c ≠ hi → f c = 0) :
        (∑ c, f c) = f lo + f hi := by
      calc
        (∑ c, f c) = ∑ c ∈ ({lo, hi} : Finset (Slot 3)), f c := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c _ outside
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
          exact zero c outside.1 outside.2
        _ = _ := by simp [same]
    have atHi : d hi = -d lo := by
      rw [pairSum d supported] at total
      linarith
    constructor
    · intro stop
      rw [pairSum (fun c => if c.val < stop.val then d c else 0)
        (fun c first last => by simp [supported c first last])]
      by_cases bHi : hi.val < stop.val
      · have bLo : lo.val < stop.val := lt_of_le_of_lt ordered bHi
        simp [bLo, bHi, not_le_of_gt bHi, atHi]
      · simp [bHi, le_of_not_gt bHi]
    · intro c
      by_cases first : c = lo
      · simp [first]
      · by_cases last : c = hi
        · simp [last, atHi]
        · simp [supported c first last]


end FairDivision.BF.Addendum.SmallThreeSparseRow
