import Mathlib.Tactic

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeGridTransport

open Set
open scoped BigOperators

/-- A strictly interior cumulative target confines any matching reply to its cell. -/
theorem mem_Ioo_of_cumulative_match {cumulative : ℝ → ℝ} (hcumulative : Monotone cumulative)
    {lower upper cut target : ℝ} (hlower : cumulative lower < target)
    (hupper : target < cumulative upper) (hmatch : cumulative cut = target) :
    cut ∈ Ioo lower upper := by
  rw [← hmatch] at hlower hupper
  exact ⟨hcumulative.reflect_lt hlower, hcumulative.reflect_lt hupper⟩

/-- In a zero-value cell, keeping a cut fixed already matches its cumulative value. -/
theorem cumulative_match_on_flat_cell {original transported : ℝ → ℝ}
    (horiginal : Monotone original) (htransported : Monotone transported)
    {lower upper cut : ℝ} (hmem : cut ∈ Icc lower upper)
    (hlower : transported lower = original lower) (hupper : transported upper = original upper)
    (hflat : original lower = original upper) : transported cut = original cut := by
  have holdLower := horiginal hmem.1
  have holdUpper := horiginal hmem.2
  have hnewLower := htransported hmem.1
  have hnewUpper := htransported hmem.2
  rw [hlower] at hnewLower
  rw [hupper, ← hflat] at hnewUpper
  rw [← hflat] at holdUpper
  exact (le_antisymm hnewUpper hnewLower).trans (le_antisymm holdUpper holdLower).symm

/-- Distinct targets force order; ties can reuse a reply or keep ordered cuts fixed. -/
theorem le_of_matched_targets {cumulative : ℝ → ℝ} {lower upper left right : ℝ}
    (hcumulative : MonotoneOn cumulative (Icc lower upper))
    (hleft : left ∈ Icc lower upper) (hright : right ∈ Icc lower upper)
    {leftTarget rightTarget : ℝ} (hleftMatch : cumulative left = leftTarget)
    (hrightMatch : cumulative right = rightTarget) (htarget : leftTarget ≤ rightTarget)
    (htie : leftTarget = rightTarget → left ≤ right) : left ≤ right := by
  rcases htarget.lt_or_eq with hlt | heq
  · rw [← hleftMatch, ← hrightMatch] at hlt
    exact (hcumulative.reflect_lt hleft hright hlt).le
  · exact htie heq

/-- Cell order handles cuts in distinct cells; use target order only within a cell. -/
theorem monotone_matched_cuts {ι κ : Type*} [Preorder ι] [LinearOrder κ]
    {cell : ι → κ} {lower upper : κ → ℝ} {cuts targets : ι → ℝ} {cumulative : ℝ → ℝ}
    (hcell : Monotone cell) (hseparated : ∀ ⦃first second⦄, first < second →
      upper first ≤ lower second)
    (hcumulative : ∀ index, MonotoneOn cumulative (Icc (lower index) (upper index)))
    (hmem : ∀ index, cuts index ∈ Icc (lower (cell index)) (upper (cell index)))
    (hmatch : ∀ index, cumulative (cuts index) = targets index)
    (htarget : ∀ ⦃first second⦄, first ≤ second → cell first = cell second →
      targets first ≤ targets second)
    (htie : ∀ ⦃first second⦄, first ≤ second → cell first = cell second →
      targets first = targets second → cuts first ≤ cuts second) : Monotone cuts := by
  intro first second horder
  rcases (hcell horder).lt_or_eq with hlt | heq
  · exact (hmem first).2.trans ((hseparated hlt).trans (hmem second).1)
  · exact le_of_matched_targets (hcumulative (cell first)) (hmem first)
      (by simpa only [heq] using hmem second) (hmatch first) (hmatch second)
      (htarget horder heq) (htie horder heq)

/-- Two points in the same closed cell move by at most its width. -/
theorem abs_sub_le_of_mem_cell {lower upper before after delta : ℝ}
    (hbefore : before ∈ Icc lower upper) (hafter : after ∈ Icc lower upper)
    (hwidth : upper - lower ≤ delta) : |after - before| ≤ delta := by
  obtain ⟨hbeforeLower, hbeforeUpper⟩ := hbefore
  obtain ⟨hafterLower, hafterUpper⟩ := hafter
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sum the endpoint errors over the intervals of a bundle. -/
theorem abs_bundle_length_change_le {ι : Type*} (pieces : Finset ι)
    {left right newLeft newRight : ι → ℝ} {delta : ℝ}
    (hleft : ∀ index ∈ pieces, |newLeft index - left index| ≤ delta)
    (hright : ∀ index ∈ pieces, |newRight index - right index| ≤ delta) :
    |(∑ index ∈ pieces, (newRight index - newLeft index)) -
      (∑ index ∈ pieces, (right index - left index))| ≤ (pieces.card : ℝ) * (2 * delta) := by
  rw [← Finset.sum_sub_distrib]
  have hpiece (index : ι) (hindex : index ∈ pieces) :
      |(newRight index - newLeft index) - (right index - left index)| ≤ 2 * delta := by
    obtain ⟨hleLower, hleUpper⟩ := abs_le.mp (hleft index hindex)
    obtain ⟨hriLower, hriUpper⟩ := abs_le.mp (hright index hindex)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ∑ index ∈ pieces, |(newRight index - newLeft index) - (right index - left index)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _index ∈ pieces, 2 * delta := Finset.sum_le_sum hpiece
    _ = _ := by simp [nsmul_eq_mul]

/-- Two intervals have four endpoints, so this bound also covers one or zero intervals. -/
theorem abs_two_interval_length_change_le {ι : Type*} (pieces : Finset ι)
    {left right newLeft newRight : ι → ℝ} {delta : ℝ}
    (hcard : pieces.card ≤ 2) (hdelta : 0 ≤ delta)
    (hleft : ∀ index ∈ pieces, |newLeft index - left index| ≤ delta)
    (hright : ∀ index ∈ pieces, |newRight index - right index| ≤ delta) :
    |(∑ index ∈ pieces, (newRight index - newLeft index)) -
      (∑ index ∈ pieces, (right index - left index))| ≤ 4 * delta := by
  have hcardReal : (pieces.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  calc
    _ ≤ (pieces.card : ℝ) * (2 * delta) := abs_bundle_length_change_le pieces hleft hright
    _ ≤ 2 * (2 * delta) := mul_le_mul_of_nonneg_right hcardReal (by positivity)
    _ = _ := by ring

/-- Starting at a common exact length, movement by at most epsilon / 8 gives
epsilon / 2 error per share and epsilon error between any two shares. -/
theorem epsilon_balance_of_two_interval_transport {Agent ι : Type*}
    (pieces : Agent → Finset ι) {left right newLeft newRight : ι → ℝ}
    {epsilon exactLength : ℝ} (hepsilon : 0 ≤ epsilon)
    (hcard : ∀ agent, (pieces agent).card ≤ 2)
    (hexact : ∀ agent, (∑ index ∈ pieces agent, (right index - left index)) = exactLength)
    (hleft : ∀ agent, ∀ index ∈ pieces agent, |newLeft index - left index| ≤ epsilon / 8)
    (hright : ∀ agent, ∀ index ∈ pieces agent, |newRight index - right index| ≤ epsilon / 8) :
    let length := fun agent => ∑ index ∈ pieces agent, (newRight index - newLeft index)
    (∀ agent, |length agent - exactLength| ≤ epsilon / 2) ∧
      ∀ first second, |length first - length second| ≤ epsilon := by
  dsimp
  have hshare (agent : Agent) :
      |(∑ index ∈ pieces agent, (newRight index - newLeft index)) - exactLength| ≤ epsilon / 2 := by
    rw [← hexact agent]
    exact (abs_two_interval_length_change_le (pieces agent) (hcard agent)
      (by positivity) (hleft agent) (hright agent)).trans (by linarith)
  refine ⟨hshare, fun first second => ?_⟩
  obtain ⟨hfirstLower, hfirstUpper⟩ := abs_le.mp (hshare first)
  obtain ⟨hsecondLower, hsecondUpper⟩ := abs_le.mp (hshare second)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Matching cumulative values at both endpoints preserves the bundle's finite sum. -/
theorem bundle_value_eq_of_cumulative_matches {ι : Type*} (pieces : Finset ι)
    {original transported : ℝ → ℝ} {left right newLeft newRight : ι → ℝ}
    (hleft : ∀ index ∈ pieces, transported (newLeft index) = original (left index))
    (hright : ∀ index ∈ pieces, transported (newRight index) = original (right index)) :
    (∑ index ∈ pieces, (transported (newRight index) - transported (newLeft index))) =
      ∑ index ∈ pieces, (original (right index) - original (left index)) := by
  refine Finset.sum_congr rfl ?_
  intro index hindex
  rw [hleft index hindex, hright index hindex]


end FairDivision.BF.Addendum.CakeGridTransport
