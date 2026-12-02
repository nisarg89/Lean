import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! The fixed-sum binomial product bound used in `commonlower`. -/

open scoped BigOperators

namespace BalancedFairDivision.Addendum.CommonCoreSmoothing

theorem choose_transfer (lower small large : ℕ) (hgap : small ≤ large) :
    small.choose lower * (large + 1).choose lower ≤
      (small + 1).choose lower * large.choose lower := by
  by_cases hzero : small < lower
  · rw [Nat.choose_eq_zero_of_lt hzero, zero_mul]
    exact Nat.zero_le _
  have hsmall : small + 1 - lower + lower = small + 1 := by omega
  have hlarge : large + 1 - lower + lower = large + 1 := by omega
  have hsub : small + 1 - lower ≤ large + 1 - lower := by omega
  have hcross : (large + 1) * (small + 1 - lower) ≤
      (small + 1) * (large + 1 - lower) := by
    calc
      _ = (large + 1 - lower) * (small + 1 - lower) +
          lower * (small + 1 - lower) := by nth_rw 1 [← hlarge]; ring
      _ ≤ (large + 1 - lower) * (small + 1 - lower) +
          lower * (large + 1 - lower) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub) _
      _ = _ := by nth_rw 2 [← hsmall]; ring
  have hpos : 0 < (small + 1 - lower) * (large + 1 - lower) :=
    Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (small.choose lower * ((large + 1).choose lower * (large + 1 - lower))) *
        (small + 1 - lower) := by ring
    _ = (small.choose lower * large.choose lower) *
        ((large + 1) * (small + 1 - lower)) := by
      rw [← Nat.choose_mul_succ_eq]; ring
    _ ≤ (small.choose lower * large.choose lower) *
        ((small + 1) * (large + 1 - lower)) := Nat.mul_le_mul_left _ hcross
    _ = ((small + 1).choose lower * large.choose lower) *
        ((small + 1 - lower) * (large + 1 - lower)) := by
      rw [show small.choose lower * large.choose lower *
          ((small + 1) * (large + 1 - lower)) =
          (small.choose lower * (small + 1)) *
            (large.choose lower * (large + 1 - lower)) by ring,
        Nat.choose_mul_succ_eq]; ring

theorem prod_choose_le_uniform {ι : Type*} (indices : Finset ι) (core : ι → ℕ)
    (lower average : ℕ) (hsum : ∑ idx ∈ indices, core idx = indices.card * average) :
    ∏ idx ∈ indices, (core idx).choose lower ≤ (average.choose lower) ^ indices.card := by
  classical
  revert hsum
  induction measure : (∑ idx ∈ indices, core idx ^ 2) using Nat.strong_induction_on
      generalizing core with
  | h bound ih =>
    intro hsum
    by_cases huniform : ∀ idx ∈ indices, core idx = average
    · calc
        _ = ∏ _idx ∈ indices, average.choose lower := by
          apply Finset.prod_congr rfl
          intro idx hidx
          rw [huniform idx hidx]
        _ ≤ (average.choose lower) ^ indices.card := by simp
    have hconstant : ∑ _idx ∈ indices, average = ∑ idx ∈ indices, core idx := by
      simpa using hsum.symm
    obtain ⟨low, hlow, hlt⟩ : ∃ idx ∈ indices, core idx < average := by
      by_contra! hnone
      obtain ⟨idx, hfail⟩ := not_forall.mp huniform
      obtain ⟨hidx, hne⟩ := not_imp.mp hfail
      exact (ne_of_lt (Finset.sum_lt_sum hnone ⟨idx, hidx, by have := hnone idx hidx; omega⟩))
        hconstant
    obtain ⟨high, hhigh, hgt⟩ : ∃ idx ∈ indices, average < core idx := by
      by_contra! hnone
      exact (ne_of_lt (Finset.sum_lt_sum hnone ⟨low, hlow, hlt⟩)) hconstant.symm
    have hne : low ≠ high := by intro heq; rw [heq] at hlt; omega
    let rest := (indices.erase high).erase low
    have hlow' : low ∈ indices.erase high := Finset.mem_erase.mpr ⟨hne, hlow⟩
    have sum_split (weight : ι → ℕ) :
        ∑ idx ∈ indices, weight idx = (∑ idx ∈ rest, weight idx) + weight low + weight high :=
      ((Finset.sum_erase_add indices weight hhigh).symm).trans
        (congrArg (· + weight high) (Finset.sum_erase_add (indices.erase high) weight hlow').symm)
    have prod_split (weight : ι → ℕ) :
        ∏ idx ∈ indices, weight idx = (∏ idx ∈ rest, weight idx) * (weight low * weight high) := by
      rw [← Finset.prod_erase_mul indices weight hhigh,
        ← Finset.prod_erase_mul (indices.erase high) weight hlow', mul_assoc]
    let next : ι → ℕ := fun idx =>
      if idx = low then core low + 1 else if idx = high then core high - 1 else core idx
    have hnextLow : next low = core low + 1 := by simp [next]
    have hnextHigh : next high = core high - 1 := by simp [next, hne.symm]
    have hrest (idx : ι) (hidx : idx ∈ rest) : next idx = core idx := by
      have hmem := Finset.mem_erase.mp hidx
      simp [next, hmem.1, (Finset.mem_erase.mp hmem.2).1]
    have hsumNext : ∑ idx ∈ indices, next idx = indices.card * average := by
      rw [sum_split next, ← hsum, sum_split core, Finset.sum_congr rfl hrest]
      change rest.sum core + next low + next high = rest.sum core + core low + core high
      rw [hnextLow, hnextHigh]
      omega
    have hdecrease : (∑ idx ∈ indices, next idx ^ 2) < bound := by
      rw [← measure, sum_split (fun idx => next idx ^ 2), sum_split (fun idx => core idx ^ 2),
        Finset.sum_congr rfl (fun idx hidx => congrArg (· ^ 2) (hrest idx hidx))]
      change rest.sum (fun idx => core idx ^ 2) + next low ^ 2 + next high ^ 2 <
        rest.sum (fun idx => core idx ^ 2) + core low ^ 2 + core high ^ 2
      rw [hnextLow, hnextHigh]
      let pred := core high - 1
      change _ + (core low + 1) ^ 2 + pred ^ 2 < _ + core low ^ 2 + core high ^ 2
      have hpred : core high = pred + 1 := by dsimp [pred]; omega
      have hgap : core low < pred := by dsimp [pred]; omega
      rw [hpred]
      nlinarith
    calc
      _ ≤ ∏ idx ∈ indices, (next idx).choose lower := by
        rw [prod_split (fun idx => (core idx).choose lower),
          prod_split (fun idx => (next idx).choose lower), hnextLow, hnextHigh,
          Finset.prod_congr rfl (fun idx hidx => congrArg (fun size : ℕ => size.choose lower)
            (hrest idx hidx))]
        apply Nat.mul_le_mul_left
        simpa only [show core high - 1 + 1 = core high by omega] using
          choose_transfer lower (core low) (core high - 1) (by omega)
      _ ≤ _ := ih _ hdecrease next rfl hsumNext

end BalancedFairDivision.Addendum.CommonCoreSmoothing
