import BalancedFairDivision.Addendum.CakeQueryModel
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic

/-! Uniform-grid interpolation of cumulative cake values. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeGridInterpolation

open Set CakeQueryModel MeasureTheory
open scoped BigOperators

noncomputable def grid (cells index : ℕ) : ℝ := (index : ℝ) / cells

private theorem scaled_grid {cells : ℕ} (positive : 0 < cells) (index : ℕ) :
    (cells : ℝ) * grid cells index = index := by
  have nonzero : (cells : ℝ) ≠ 0 := by positivity
  simp [grid, mul_div_cancel₀, nonzero]

theorem grid_monotone (cells : ℕ) : Monotone (grid cells) := by
  intro first second ordered
  exact div_le_div_of_nonneg_right (by exact_mod_cast ordered) (by positivity)

private noncomputable def ramp (cells index : ℕ) (point : ℝ) : ℝ :=
  min 1 (max 0 ((cells : ℝ) * point - index))

noncomputable def interpolate (cells : ℕ) (cumulative : ℝ → ℝ) (point : ℝ) : ℝ :=
  cumulative (grid cells 0) + ∑ index ∈ Finset.range cells,
    (cumulative (grid cells (index + 1)) - cumulative (grid cells index)) *
      ramp cells index point

theorem continuous_interpolate (cells : ℕ) (cumulative : ℝ → ℝ) :
    Continuous (interpolate cells cumulative) := by
  unfold interpolate ramp
  fun_prop

theorem monotone_interpolate (cells : ℕ) {cumulative : ℝ → ℝ}
    (hmono : Monotone cumulative) : Monotone (interpolate cells cumulative) := by
  intro left right ordered
  unfold interpolate
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro index _
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hmono (grid_monotone cells (by omega))))
  exact min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_right (mul_le_mul_of_nonneg_left ordered (by positivity)) _))

private theorem sum_eq_prefix {term : ℕ → ℝ} {used cells : ℕ} (hle : used ≤ cells)
  (hzero : ∀ index, used ≤ index → index < cells → term index = 0) :
  ∑ index ∈ Finset.range used, term index = ∑ index ∈ Finset.range cells, term index := by
  refine Finset.sum_subset (Finset.range_mono hle) ?_
  intro index hindex hnot
  exact hzero index (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hnot))
    (Finset.mem_range.mp hindex)

theorem interpolate_on_cell {cells index : ℕ} (hindex : index < cells)
    (cumulative : ℝ → ℝ) {point : ℝ}
    (hpoint : point ∈ Icc (grid cells index) (grid cells (index + 1))) :
    interpolate cells cumulative point = cumulative (grid cells index) +
      (cumulative (grid cells (index + 1)) - cumulative (grid cells index)) *
        ((cells : ℝ) * point - index) := by
  have positive : 0 < cells := by omega
  have lower : (index : ℝ) ≤ (cells : ℝ) * point := by
    rw [← scaled_grid positive index]
    exact mul_le_mul_of_nonneg_left hpoint.1 (by positivity)
  have upper : (cells : ℝ) * point ≤ (index : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← scaled_grid positive (index + 1)]
    exact mul_le_mul_of_nonneg_left hpoint.2 (by positivity)
  unfold interpolate
  rw [← sum_eq_prefix (used := index + 1) (Nat.succ_le_of_lt hindex) (fun later hle _ => by
    have hcast : (index : ℝ) + 1 ≤ later := by exact_mod_cast hle
    simp [ramp, max_eq_left (show (cells : ℝ) * point - later ≤ 0 by linarith)])]
  rw [Finset.sum_range_succ, ramp, max_eq_right (sub_nonneg.mpr lower),
    min_eq_right (show (cells : ℝ) * point - index ≤ 1 by linarith)]
  have completed : (∑ earlier ∈ Finset.range index,
      (cumulative (grid cells (earlier + 1)) - cumulative (grid cells earlier)) *
        ramp cells earlier point) = cumulative (grid cells index) - cumulative (grid cells 0) := by
    calc
      _ = ∑ earlier ∈ Finset.range index,
          (cumulative (grid cells (earlier + 1)) - cumulative (grid cells earlier)) := by
        apply Finset.sum_congr rfl
        intro earlier hearlier
        have hcast : (earlier : ℝ) + 1 ≤ index := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hearlier)
        have hone : 1 ≤ (cells : ℝ) * point - earlier := by linarith
        simp [ramp, min_eq_left (hone.trans (le_max_right _ _))]
      _ = _ := Finset.sum_range_sub (cumulative ∘ grid cells) index
  rw [completed]
  ring

theorem interpolate_at_grid {cells index : ℕ} (positive : 0 < cells) (hindex : index ≤ cells)
    (cumulative : ℝ → ℝ) :
    interpolate cells cumulative (grid cells index) = cumulative (grid cells index) := by
  rcases Nat.lt_or_eq_of_le hindex with hlt | heq
  · rw [interpolate_on_cell hlt cumulative ⟨le_rfl, grid_monotone cells (by omega)⟩,
      scaled_grid positive]
    ring
  · subst index
    have previous : cells - 1 < cells := by omega
    have next : cells - 1 + 1 = cells := by omega
    rw [interpolate_on_cell previous cumulative
      ⟨grid_monotone cells (by omega), by rw [next]⟩, next, scaled_grid positive]
    have hcast : ((cells - 1 : ℕ) : ℝ) + 1 = cells := by exact_mod_cast next
    rw [show (cells : ℝ) - ((cells - 1 : ℕ) : ℝ) = 1 by linarith, mul_one]
    ring

theorem interpolate_grid_value (valuation : Valuation) {cells left right : ℕ}
    (positive : 0 < cells) (ordered : left ≤ right) (hright : right ≤ cells) :
    interpolate cells (valuation.value 0) (grid cells right) -
      interpolate cells (valuation.value 0) (grid cells left) =
        valuation.value (grid cells left) (grid cells right) := by
  rw [interpolate_at_grid positive hright, interpolate_at_grid positive (ordered.trans hright)]
  have hzero : 0 ≤ grid cells left := by unfold grid; positivity
  linarith [valuation.value_add hzero (grid_monotone cells ordered)]

theorem exists_interpolated_cut {cells index : ℕ} (hindex : index < cells)
    {cumulative : ℝ → ℝ} {target : ℝ}
    (hlower : cumulative (grid cells index) < target)
    (hupper : target < cumulative (grid cells (index + 1))) :
    ∃ cut ∈ Ioo (grid cells index) (grid cells (index + 1)),
      interpolate cells cumulative cut = target := by
  have positive : 0 < cells := by omega
  have leftMatch := interpolate_at_grid positive hindex.le cumulative
  have rightMatch := interpolate_at_grid positive (Nat.succ_le_of_lt hindex) cumulative
  obtain ⟨cut, hcut, htarget⟩ := intermediate_value_Icc (grid_monotone cells (by omega : index ≤ index + 1))
    (continuous_interpolate cells cumulative).continuousOn
    (show target ∈ Icc (interpolate cells cumulative (grid cells index))
      (interpolate cells cumulative (grid cells (index + 1))) by
        rw [leftMatch, rightMatch]; exact ⟨hlower.le, hupper.le⟩)
  refine ⟨cut, ⟨hcut.1.lt_of_ne ?_, hcut.2.lt_of_ne ?_⟩, htarget⟩
  · intro heq
    rw [← heq, leftMatch] at htarget
    exact hlower.ne htarget
  · intro heq
    rw [heq, rightMatch] at htarget
    exact hupper.ne htarget.symm

private theorem valuation_cumulative_monotone (valuation : Valuation) :
    Monotone (valuation.value 0) := fun _ _ ordered => valuation.value_mono le_rfl ordered

private noncomputable def asStieltjes (cells : ℕ) {cumulative : ℝ → ℝ}
    (hmono : Monotone cumulative) : StieltjesFunction ℝ where
  toFun := interpolate cells cumulative
  mono' := monotone_interpolate cells hmono
  right_continuous' _ := (continuous_interpolate cells cumulative).continuousAt.continuousWithinAt

private theorem stieltjes_interval (cells : ℕ) {cumulative : ℝ → ℝ}
    (hmono : Monotone cumulative) (left right : ℝ) :
    (asStieltjes cells hmono).measure (Icc left right) = ENNReal.ofReal
      (interpolate cells cumulative right - interpolate cells cumulative left) := by
  have hcontinuous : Continuous (asStieltjes cells hmono : ℝ → ℝ) :=
    continuous_interpolate cells cumulative
  have hlimit : Function.leftLim (asStieltjes cells hmono) left = asStieltjes cells hmono left :=
    hcontinuous.continuousAt.continuousWithinAt.leftLim_eq
  rw [StieltjesFunction.measure_Icc, hlimit]
  rfl

/-- The atomless probability valuation with the interpolated cumulative values. -/
noncomputable def interpolatedValuation (valuation : Valuation) {cells : ℕ}
    (positive : 0 < cells) : Valuation := by
  let stieltjes := asStieltjes cells (valuation_cumulative_monotone valuation)
  have gridZero : grid cells 0 = 0 := by simp [grid]
  have gridOne : grid cells cells = 1 := div_self (by positivity)
  have hzero : interpolate cells (valuation.value 0) 0 = 0 := by
    simpa only [gridZero, Valuation.value_self] using
      interpolate_at_grid positive (Nat.zero_le cells) (valuation.value 0)
  have hone : interpolate cells (valuation.value 0) 1 = 1 := by
    simpa only [gridOne, Valuation.value_cake] using
      interpolate_at_grid positive le_rfl (valuation.value 0)
  have hfull : stieltjes.measure (Icc (0 : ℝ) 1) = 1 := by
    simp only [stieltjes, stieltjes_interval, hzero, hone, sub_zero, ENNReal.ofReal_one]
  refine ⟨stieltjes.measure.restrict (Icc 0 1), ⟨?_⟩, ⟨?_⟩, ?_⟩
  · simpa only [Measure.restrict_apply_univ] using hfull
  · intro point
    have hsingle : stieltjes.measure {point} = 0 := by
      dsimp only [stieltjes]
      rw [← Icc_self, stieltjes_interval, sub_self, ENNReal.ofReal_zero]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hsingle) bot_le
  · simpa only [Measure.restrict_apply_self] using hfull

theorem interpolatedValuation_value (valuation : Valuation) {cells : ℕ} (positive : 0 < cells)
    {left right : ℝ} (hleft : 0 ≤ left) (ordered : left ≤ right) (hright : right ≤ 1) :
    (interpolatedValuation valuation positive).value left right =
      interpolate cells (valuation.value 0) right - interpolate cells (valuation.value 0) left := by
  change ((asStieltjes cells (valuation_cumulative_monotone valuation)).measure.restrict
    (Icc 0 1)).real (Icc left right) = _
  rw [Measure.real, Measure.restrict_eq_self _ (Icc_subset_Icc hleft hright), stieltjes_interval,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (monotone_interpolate cells (valuation_cumulative_monotone valuation) ordered))]

theorem interpolate_strictly_inside_cell {cells index : ℕ} (hindex : index < cells)
    {cumulative : ℝ → ℝ} {point : ℝ}
    (hpoint : point ∈ Ioo (grid cells index) (grid cells (index + 1)))
    (hmass : cumulative (grid cells index) < cumulative (grid cells (index + 1))) :
    interpolate cells cumulative point ∈
      Ioo (cumulative (grid cells index)) (cumulative (grid cells (index + 1))) := by
  have positive : 0 < cells := by omega
  have lower : (index : ℝ) < (cells : ℝ) * point := by
    rw [← scaled_grid positive index]
    exact mul_lt_mul_of_pos_left hpoint.1 (by positivity)
  have upper : (cells : ℝ) * point < (index : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← scaled_grid positive (index + 1)]
    exact mul_lt_mul_of_pos_left hpoint.2 (by positivity)
  have htUpper : (cells : ℝ) * point - index < 1 := by linarith
  have hprodUpper := mul_lt_mul_of_pos_left htUpper (sub_pos.mpr hmass)
  rw [mul_one] at hprodUpper
  rw [interpolate_on_cell hindex cumulative ⟨hpoint.1.le, hpoint.2.le⟩]
  exact ⟨by linarith [mul_pos (sub_pos.mpr hmass) (sub_pos.mpr lower)], by linarith⟩

theorem original_cut_matches_target (valuation : Valuation) {cells index : ℕ} {target cut : ℝ}
    (hlower : valuation.value 0 (grid cells index) < target)
    (hupper : target < valuation.value 0 (grid cells (index + 1)))
    (ordered : grid cells index ≤ cut)
    (hvalue : valuation.value (grid cells index) cut = target - valuation.value 0 (grid cells index)) :
    cut ∈ Ioo (grid cells index) (grid cells (index + 1)) ∧ valuation.value 0 cut = target := by
  have hzero : 0 ≤ grid cells index := by unfold grid; positivity
  have hmatched : valuation.value 0 cut = target := by
    linarith [valuation.value_add hzero ordered]
  refine ⟨⟨ordered.lt_of_ne ?_, lt_of_not_ge ?_⟩, hmatched⟩
  · intro heq
    rw [← heq] at hmatched
    exact hlower.ne hmatched
  · intro hge
    apply (not_le_of_gt hupper)
    rw [← hmatched]
    exact valuation.value_mono le_rfl hge

theorem exists_original_cut_matching_target (valuation : Valuation) {cells index : ℕ} {target : ℝ}
    (hlower : valuation.value 0 (grid cells index) < target)
    (hupper : target < valuation.value 0 (grid cells (index + 1))) :
    ∃ cut ∈ Ioo (grid cells index) (grid cells (index + 1)),
      valuation.value (grid cells index) cut = target - valuation.value 0 (grid cells index) ∧
      valuation.value 0 cut = target := by
  have hzero : 0 ≤ grid cells index := by unfold grid; positivity
  have hgrid := grid_monotone cells (Nat.le_succ index)
  have hadd := valuation.value_add hzero hgrid
  obtain ⟨cut, hcut, hvalue⟩ := valuation.cut_exists hgrid
    (show 0 ≤ target - valuation.value 0 (grid cells index) by linarith)
    (show target - valuation.value 0 (grid cells index) ≤
      valuation.value (grid cells index) (grid cells (index + 1)) by linarith)
  obtain ⟨hinside, hmatched⟩ := original_cut_matches_target valuation hlower hupper hcut.1 hvalue
  exact ⟨cut, hinside, hvalue, hmatched⟩

theorem grid_width_le (index : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    grid ⌈8 / epsilon⌉₊ (index + 1) - grid ⌈8 / epsilon⌉₊ index ≤ epsilon / 8 := by
  have hlarge : 8 / epsilon ≤ (⌈8 / epsilon⌉₊ : ℝ) := Nat.le_ceil _
  have hpositive : (0 : ℝ) < ⌈8 / epsilon⌉₊ := (by positivity : 0 < 8 / epsilon).trans_le hlarge
  have hwidth : grid ⌈8 / epsilon⌉₊ (index + 1) - grid ⌈8 / epsilon⌉₊ index =
      1 / (⌈8 / epsilon⌉₊ : ℝ) := by
    rw [grid, grid, ← sub_div, Nat.cast_add, Nat.cast_one]
    ring
  rw [hwidth]
  exact (div_le_iff₀ hpositive).2 (by linarith [(div_le_iff₀ hepsilon).1 hlarge])

theorem interior_grid_count (cells : ℕ) : (Finset.Ioo 0 cells).card = cells - 1 := by simp

theorem query_count_le (cells agents intervals : ℕ) (hintervals : intervals ≤ 2 * agents) :
    (Finset.Ioo 0 cells).card + (intervals - 1) ≤ (cells - 1) + (2 * agents - 1) := by
  rw [interior_grid_count]
  omega

end FairDivision.BF.Addendum.CakeGridInterpolation
