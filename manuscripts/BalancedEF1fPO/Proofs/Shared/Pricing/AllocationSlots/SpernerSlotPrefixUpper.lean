import FairDivision.Computation.Optimization.Prefixes.PrefixEnvelope
import Mathlib.Order.Interval.Finset.Nat

/-!
# One side of the manuscript's signed-slot/prefix identity

An injective assignment to ranked slots selects at most `t+1` items in
ranks `0,...,t`. Thus the value selected at each rank threshold is bounded
by the existing finite prefix maximum. The finite-sum interchange that
turns rank coefficients into these thresholds, and the converse optimal
slot assignment, are separate proof obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The items assigned to ranks at most `t` occupy distinct positions
among the first `t+1` slots. -/
theorem slotRankPrefix_card_le {α : Type*} [DecidableEq α]
    {r : ℕ} (X : Finset α) (rank : α → Fin (r + 1))
    (hrank : (X : Set α).InjOn rank) (t : Fin (r + 1)) :
    (X.filter (fun x => rank x ≤ t)).card ≤ t.val + 1 := by
  let Y := X.filter (fun x => rank x ≤ t)
  have hmaps : Set.MapsTo (fun x : α => (rank x).val)
      (Y : Set α) (Finset.range (t.val + 1) : Set ℕ) := by
    intro x hx
    have hxt : rank x ≤ t := (Finset.mem_filter.mp hx).2
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  have hinj : (Y : Set α).InjOn (fun x => (rank x).val) := by
    intro x hx y hy hxy
    apply hrank (Finset.filter_subset _ _ hx)
      (Finset.filter_subset _ _ hy)
    exact Fin.ext hxy
  have hcard := Finset.card_le_card_of_injOn
    (fun x : α => (rank x).val) hmaps hinj
  simpa [Y] using hcard

/-- Each threshold slice is bounded by the already defined prefix maximum. -/
theorem slotRankPrefix_le_finitePrefixBest {α : Type*}
    [DecidableEq α] {r : ℕ}
    (u : α → ℝ) (X : Finset α)
    (rank : α → Fin (r + 1))
    (hrank : (X : Set α).InjOn rank)
    (t : Fin (r + 1)) :
    (∑ x ∈ X.filter (fun x => rank x ≤ t), u x) ≤
      finitePrefixBest u X (t.val + 1) := by
  have hcard := slotRankPrefix_card_le X rank hrank t
  have hmem : X.filter (fun x => rank x ≤ t) ∈
      finitePrefixCandidates X (t.val + 1) := by
    simp only [finitePrefixCandidates, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, hcard⟩
  unfold finitePrefixBest
  rw [Finset.le_sup'_iff]
  exact ⟨X.filter (fun x => rank x ≤ t), hmem, le_rfl⟩

/-- The number of rank thresholds containing `h` is its descending
slot coefficient `r+1-h`. -/
theorem slotRank_tail_card {r : ℕ} (h : Fin (r + 1)) :
    ((Finset.range (r + 1)).filter (fun t => h.val ≤ t)).card =
      r + 1 - h.val := by
  have heq : (Finset.range (r + 1)).filter
      (fun t => h.val ≤ t) = Finset.Ico h.val (r + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [heq, Nat.card_Ico]


/-- A descending slot coefficient counts the later rank thresholds. -/
theorem slotRank_weighted_sum_eq_prefix_slices {α : Type*}
    [DecidableEq α] {r : ℕ}
    (u : α → ℝ) (X : Finset α)
    (rank : α → Fin (r + 1)) :
    (∑ x ∈ X, ((r + 1 - (rank x).val : ℕ) : ℝ) * u x) =
      ∑ t ∈ Finset.range (r + 1),
        ∑ x ∈ X.filter (fun x => (rank x).val ≤ t), u x := by
  have hcoeff (x : α) :
      ((r + 1 - (rank x).val : ℕ) : ℝ) =
        ∑ t ∈ Finset.range (r + 1),
          if (rank x).val ≤ t then (1 : ℝ) else 0 := by
    rw [← slotRank_tail_card (rank x)]
    simp
  calc
    (∑ x ∈ X, ((r + 1 - (rank x).val : ℕ) : ℝ) * u x) =
        ∑ x ∈ X,
          (∑ t ∈ Finset.range (r + 1),
            if (rank x).val ≤ t then (1 : ℝ) else 0) * u x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hcoeff]
    _ = ∑ x ∈ X, ∑ t ∈ Finset.range (r + 1),
          if (rank x).val ≤ t then u x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t _
          split_ifs <;> simp
    _ = ∑ t ∈ Finset.range (r + 1), ∑ x ∈ X,
          if (rank x).val ≤ t then u x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ t ∈ Finset.range (r + 1),
          ∑ x ∈ X.filter (fun x => (rank x).val ≤ t), u x := by
          apply Finset.sum_congr rfl
          intro t _
          simp only [Finset.sum_filter]

/-- Any injective use of the ranked slots has at most the manuscript's
sum of prefix maxima on that sign side. -/
theorem slotRank_weighted_sum_le_prefixes {α : Type*}
    [DecidableEq α] {r : ℕ}
    (u : α → ℝ) (X : Finset α)
    (rank : α → Fin (r + 1))
    (hrank : (X : Set α).InjOn rank) :
    (∑ x ∈ X, ((r + 1 - (rank x).val : ℕ) : ℝ) * u x) ≤
      ∑ t ∈ Finset.range (r + 1),
        finitePrefixBest u X (t + 1) := by
  rw [slotRank_weighted_sum_eq_prefix_slices u X rank]
  apply Finset.sum_le_sum
  intro t ht
  have htt : t < r + 1 := Finset.mem_range.mp ht
  simpa only [Fin.le_def] using
    slotRankPrefix_le_finitePrefixBest u X rank hrank
      (⟨t, htt⟩ : Fin (r + 1))

end FairDivision.FE
