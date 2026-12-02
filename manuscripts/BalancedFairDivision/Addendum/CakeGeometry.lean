import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Endpoint estimates for the physical pieces in the identical-cake proof. -/

open Set MeasureTheory
open scoped symmDiff

namespace BalancedFairDivision.Addendum.CakeGeometry

theorem measurableSet_twoIntervals (left₁ right₁ left₂ right₂ : ℝ) :
    MeasurableSet (Icc left₁ right₁ ∪ Icc left₂ right₂) :=
  measurableSet_Icc.union measurableSet_Icc

private theorem interval_symmDiff_subset (left right left' right' : ℝ) :
    Icc left right ∆ Icc left' right' ⊆ uIcc left left' ∪ uIcc right right' := by
  intro point hp
  by_contra hout
  simp only [mem_union, not_or, uIcc, mem_Icc, min_le_iff, le_max_iff] at hout
  have hlo : left ≤ point ↔ left' ≤ point := by grind
  have hhi : point ≤ right ↔ point ≤ right' := by grind
  change point ∈ (Icc left right \ Icc left' right') ∪
    (Icc left' right' \ Icc left right) at hp
  simp only [mem_union, mem_sdiff, mem_Icc] at hp
  tauto

theorem volume_interval_symmDiff_le (left right left' right' : ℝ) :
    volume (Icc left right ∆ Icc left' right') ≤
      ENNReal.ofReal |left - left'| + ENNReal.ofReal |right - right'| := by
  calc
    _ ≤ volume (uIcc left left' ∪ uIcc right right') :=
      measure_mono (interval_symmDiff_subset left right left' right')
    _ ≤ volume (uIcc left left') + volume (uIcc right right') := measure_union_le _ _
    _ = _ := by rw [Real.volume_interval, Real.volume_interval,
      abs_sub_comm left' left, abs_sub_comm right' right]

theorem volume_twoIntervals_symmDiff_le
    (left₁ right₁ left₂ right₂ left₁' right₁' left₂' right₂' : ℝ) :
    volume ((Icc left₁ right₁ ∪ Icc left₂ right₂) ∆
        (Icc left₁' right₁' ∪ Icc left₂' right₂')) ≤
      (ENNReal.ofReal |left₁ - left₁'| + ENNReal.ofReal |right₁ - right₁'|) +
        (ENNReal.ofReal |left₂ - left₂'| + ENNReal.ofReal |right₂ - right₂'|) := by
  have union_subset (first second first' second' : Set ℝ) :
      (first ∪ second) ∆ (first' ∪ second') ⊆
        (first ∆ first') ∪ (second ∆ second') := by
    intro point hp
    change point ∈ ((first ∪ second) \ (first' ∪ second')) ∪
      ((first' ∪ second') \ (first ∪ second)) at hp
    change point ∈ ((first \ first') ∪ (first' \ first)) ∪
      ((second \ second') ∪ (second' \ second))
    simp only [mem_union, mem_sdiff] at *
    tauto
  calc
    _ ≤ volume ((Icc left₁ right₁ ∆ Icc left₁' right₁') ∪
        (Icc left₂ right₂ ∆ Icc left₂' right₂')) := measure_mono (union_subset _ _ _ _)
    _ ≤ volume (Icc left₁ right₁ ∆ Icc left₁' right₁') +
        volume (Icc left₂ right₂ ∆ Icc left₂' right₂') := measure_union_le _ _
    _ ≤ _ := add_le_add (volume_interval_symmDiff_le ..) (volume_interval_symmDiff_le ..)

end BalancedFairDivision.Addendum.CakeGeometry
