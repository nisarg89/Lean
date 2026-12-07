import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSlotPrefixUpper
import FairDivision.Computation.Optimization.Convexity.SortedPrefixBest

/-!
# Realizing the manuscript's prefix score with sorted slots

For a nonnegative finite score list, give each item its position in a
descending enumeration. Every slot threshold then selects exactly the first
entries of that enumeration. The already proved sorted-prefix theorem shows
that this assignment attains the sum of all finite prefix maxima.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The zero-based descending position of a listed item, padded with rank
zero outside the candidate set. -/
noncomputable def descendingSlotRank {α : Type*} [DecidableEq α]
    {r : ℕ} (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1)
    (x : α) : Fin (r + 1) :=
  if hx : x ∈ X then
    ⟨(descendingList u X).idxOf x, by
      have hmem : x ∈ descendingList u X :=
        (mem_descendingList u X x).mpr hx
      have hlt := List.idxOf_lt_length_iff.mpr hmem
      rw [descendingList_length] at hlt
      omega⟩
  else 0

theorem descendingSlotRank_val_of_mem {α : Type*} [DecidableEq α]
    {r : ℕ} (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1)
    {x : α} (hx : x ∈ X) :
    (descendingSlotRank u X hcap x).val =
      (descendingList u X).idxOf x := by
  simp [descendingSlotRank, hx]

theorem descendingSlotRank_injOn {α : Type*} [DecidableEq α]
    {r : ℕ} (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1) :
    (X : Set α).InjOn (descendingSlotRank u X hcap) := by
  intro x hx y hy hxy
  have hidx : (descendingList u X).idxOf x =
      (descendingList u X).idxOf y := by
    have hv := congrArg Fin.val hxy
    rwa [descendingSlotRank_val_of_mem u X hcap hx,
      descendingSlotRank_val_of_mem u X hcap hy] at hv
  have hxL : x ∈ descendingList u X :=
    (mem_descendingList u X x).mpr hx
  exact (List.idxOf_inj hxL).mp hidx

/-- Each ranked threshold is literally the corresponding descending-list
prefix, including when fewer than `t+1` items are present. -/
theorem descendingSlotRank_slice {α : Type*} [DecidableEq α]
    {r : ℕ} (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1)
    (t : ℕ) (ht : t < r + 1) :
    X.filter (fun x => (descendingSlotRank u X hcap x).val ≤ t) =
      ((descendingList u X).take (t + 1)).toFinset := by
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hx, hrank⟩
    have hxL : x ∈ descendingList u X :=
      (mem_descendingList u X x).mpr hx
    apply (List.mem_take_iff_idxOf_lt hxL).mpr
    rw [descendingSlotRank_val_of_mem u X hcap hx] at hrank
    omega
  · intro htake
    have hxL : x ∈ descendingList u X :=
      List.mem_of_mem_take htake
    have hx : x ∈ X := (mem_descendingList u X x).mp hxL
    refine ⟨hx, ?_⟩
    have hidx := (List.mem_take_iff_idxOf_lt hxL).mp htake
    rw [descendingSlotRank_val_of_mem u X hcap hx]
    omega

/-- Sorting realizes all finite prefix maxima simultaneously. -/
theorem exists_slotRank_weighted_sum_eq_prefixes {α : Type*}
    [DecidableEq α] {r : ℕ}
    (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x) :
    ∃ rank : α → Fin (r + 1),
      (X : Set α).InjOn rank ∧
      (∑ x ∈ X, ((r + 1 - (rank x).val : ℕ) : ℝ) * u x) =
        ∑ t ∈ Finset.range (r + 1),
          finitePrefixBest u X (t + 1) := by
  let rank := descendingSlotRank u X hcap
  refine ⟨rank, descendingSlotRank_injOn u X hcap, ?_⟩
  calc
    (∑ x ∈ X, ((r + 1 - (rank x).val : ℕ) : ℝ) * u x) =
        ∑ t ∈ Finset.range (r + 1),
          ∑ x ∈ X.filter (fun x => (rank x).val ≤ t), u x :=
      slotRank_weighted_sum_eq_prefix_slices u X rank
    _ = ∑ t ∈ Finset.range (r + 1),
          finitePrefixBest u X (t + 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htt : t < r + 1 := Finset.mem_range.mp ht
      rw [show X.filter (fun x => (rank x).val ≤ t) =
          ((descendingList u X).take (t + 1)).toFinset from
        descendingSlotRank_slice u X hcap t htt]
      exact (finitePrefixBest_eq_descending_sum u X (t + 1) hnonneg).symm

/-- The canonical descending rank itself realizes every finite prefix
maximum; this exposes the concrete rank used by the manuscript's flow. -/
theorem descendingSlotRank_weighted_sum_eq_prefixes {α : Type*}
    [DecidableEq α] {r : ℕ}
    (u : α → ℝ) (X : Finset α) (hcap : X.card ≤ r + 1)
    (hnonneg : ∀ x ∈ X, 0 ≤ u x) :
    (∑ x ∈ X,
      ((r + 1 - (descendingSlotRank u X hcap x).val : ℕ) : ℝ) * u x) =
      ∑ t ∈ Finset.range (r + 1),
        finitePrefixBest u X (t + 1) := by
  rw [slotRank_weighted_sum_eq_prefix_slices]
  apply Finset.sum_congr rfl
  intro t ht
  have htt : t < r + 1 := Finset.mem_range.mp ht
  rw [descendingSlotRank_slice u X hcap t htt]
  exact (finitePrefixBest_eq_descending_sum u X (t + 1) hnonneg).symm

end FairDivision.FE
