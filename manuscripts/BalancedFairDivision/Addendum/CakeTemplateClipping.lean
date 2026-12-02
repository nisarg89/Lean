import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.NormNum

/-! The component count for clipping the cake-identical template to its two slots. -/

namespace FairDivision.BF.Addendum.CakeTemplateClipping

open scoped BigOperators Classical

/-- A clipped interval is positive exactly when its clipped endpoints are strictly ordered. -/
def PositiveClip (left right slotLeft slotRight : ℝ) : Prop :=
  max left slotLeft < min right slotRight

theorem clip_interval (left right slotLeft slotRight : ℝ) :
    Set.Icc left right ∩ Set.Icc slotLeft slotRight =
      Set.Icc (max left slotLeft) (min right slotRight) :=
  Set.Icc_inter_Icc

theorem eq_of_two_positive_clips {intervals : ℕ} {left right : Fin intervals → ℝ}
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    {first second : Fin intervals}
    (firstLeft : PositiveClip (left first) (right first) 0 1)
    (firstRight : PositiveClip (left first) (right first) 2 3)
    (secondLeft : PositiveClip (left second) (right second) 0 1)
    (secondRight : PositiveClip (left second) (right second) 2 3) : first = second := by
  have spansGap {index : Fin intervals}
      (hitsLeft : PositiveClip (left index) (right index) 0 1)
      (hitsRight : PositiveClip (left index) (right index) 2 3) :
      left index < 1 ∧ 2 < right index := by
    unfold PositiveClip at hitsLeft hitsRight
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hitsLeft (min_le_right _ _)),
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hitsRight (min_le_left _ _))⟩
  have noEarlier {before after : Fin intervals} (earlier : before < after)
      (endsAfter : 2 < right before) (startsBefore : left after < 1) : False := by
    have : (2 : ℝ) < 1 :=
      lt_of_lt_of_le endsAfter ((ordered earlier).trans startsBefore.le)
    exact (not_lt_of_ge (by norm_num : (1 : ℝ) ≤ 2)) this
  rcases lt_trichotomy first second with earlier | equal | later
  · exact (noEarlier earlier (spansGap firstLeft firstRight).2
      (spansGap secondLeft secondRight).1).elim
  · exact equal
  · exact (noEarlier later (spansGap secondLeft secondRight).2
      (spansGap firstLeft firstRight).1).elim

/-- The number of positive slot intersections of one template interval, before merging. -/
noncomputable def clipCount (left right : ℝ) : ℕ :=
  (if PositiveClip left right 0 1 then 1 else 0) +
    (if PositiveClip left right 2 3 then 1 else 0)

/-- Degenerate template intervals do not contribute to the input count. -/
noncomputable def positiveTemplateCount {intervals : ℕ} (left right : Fin intervals → ℝ) : ℕ :=
  (Finset.univ.filter fun index => left index < right index).card

theorem total_clipCount_le {intervals : ℕ} {left right : Fin intervals → ℝ}
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second) :
    (∑ index, clipCount (left index) (right index)) ≤ positiveTemplateCount left right + 1 := by
  let split (index : Fin intervals) : Prop :=
    PositiveClip (left index) (right index) 0 1 ∧ PositiveClip (left index) (right index) 2 3
  have splitBudget : (Finset.univ.filter split).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro first second firstMem secondMem
    have firstSplit : split first := (Finset.mem_filter.mp firstMem).2
    have secondSplit : split second := (Finset.mem_filter.mp secondMem).2
    exact eq_of_two_positive_clips ordered firstSplit.1 firstSplit.2 secondSplit.1 secondSplit.2
  have splitSum : (∑ index, if split index then (1 : ℕ) else 0) =
      (Finset.univ.filter split).card :=
    Finset.sum_boole split Finset.univ
  have inputPositive {lo hi slotLo slotHi : ℝ} (hit : PositiveClip lo hi slotLo slotHi) :
      lo < hi :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hit (min_le_left _ _))
  calc
    (∑ index, clipCount (left index) (right index)) ≤
        ∑ index, ((if left index < right index then 1 else 0) +
          (if split index then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro index _
      by_cases hitsLeft : PositiveClip (left index) (right index) 0 1 <;>
        by_cases hitsRight : PositiveClip (left index) (right index) 2 3
      · simp [clipCount, split, hitsLeft, hitsRight, inputPositive hitsLeft]
      · simp [clipCount, split, hitsLeft, hitsRight, inputPositive hitsLeft]
      · simp [clipCount, split, hitsLeft, hitsRight, inputPositive hitsRight]
      · simp [clipCount, split, hitsLeft, hitsRight]
    _ = positiveTemplateCount left right + (Finset.univ.filter split).card := by
      simp [Finset.sum_add_distrib, positiveTemplateCount, splitSum]
    _ ≤ positiveTemplateCount left right + 1 := Nat.add_le_add_left splitBudget _

/-- Fewer than `3 * p` positive clips across `p` labels leave one label with at most two. -/
theorem exists_label_clipCount_le_two {intervals p : ℕ} {left right : Fin intervals → ℝ}
    (label : Fin intervals → Fin p) (positiveLabels : 0 < p)
    (ordered : ∀ ⦃first second⦄, first < second → right first ≤ left second)
    (budget : positiveTemplateCount left right ≤ 3 * p - 2) :
    ∃ agent : Fin p, (∑ index with label index = agent, clipCount (left index) (right index)) ≤ 2 := by
  have total := total_clipCount_le ordered
  have belowThree : (∑ index, clipCount (left index) (right index)) < Fintype.card (Fin p) • 3 := by
    rw [Fintype.card_fin, Nat.nsmul_eq_mul]
    omega
  obtain ⟨agent, few⟩ := Fintype.exists_sum_fiber_lt_of_sum_lt_nsmul label belowThree
  exact ⟨agent, Nat.le_of_lt_succ few⟩


end FairDivision.BF.Addendum.CakeTemplateClipping
