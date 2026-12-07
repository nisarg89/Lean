import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRealization

/-!
# The sorted slotting exactly realizes the manuscript's prefix potential

This is the converse of the ranked-flow upper bound. Each sign group is
sorted by absolute price; the concrete descending rank attains all prefix
maxima at once, including the zero padding when the group is short.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- On an item of a fixed signed bundle, the constructed slot rank is
literally its position in that bundle's descending price-magnitude list. -/
theorem spernerSortedSlotRank_eq_descending {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) (g : Fin m)
    (hg : g ∈ spernerSignedBundle p B i b) :
    ((spernerSortedSlotAssignment p B hB).slot g).2.2 =
      descendingSlotRank (fun x => |(p x : ℝ)|)
        (spernerSignedBundle p B i b)
        (spernerSignedBundle_card_le p B hB i b) g := by
  have hi : B g = i := by
    have hbundle := (Finset.mem_filter.mp hg).1
    change g ∈ (Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i) at hbundle
    exact (Finset.mem_filter.mp hbundle).2
  have hb : spernerPriceSign p g = b := (Finset.mem_filter.mp hg).2
  simp [spernerSortedSlotAssignment, hi, hb]

/-- The sorted assignment attains the full finite-prefix sum separately
within each agent/sign group. -/
theorem spernerSortedSlot_group_price_eq_prefixes {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    (∑ g ∈ spernerSignedSlotItems
        (spernerSortedSlotAssignment p B hB) i b,
      (((m / n + 1 -
        ((spernerSortedSlotAssignment p B hB).slot g).2.2.val : ℕ) : ℝ) *
        |(p g : ℝ)|)) =
      ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(p g : ℝ)|)
          (spernerSignedBundle p B i b) (t + 1) := by
  rw [spernerSortedSlotItems_eq_signedBundle]
  calc
    (∑ g ∈ spernerSignedBundle p B i b,
      (((m / n + 1 -
        ((spernerSortedSlotAssignment p B hB).slot g).2.2.val : ℕ) : ℝ) *
        |(p g : ℝ)|)) =
      ∑ g ∈ spernerSignedBundle p B i b,
        ((m / n + 1 -
          (descendingSlotRank (fun x => |(p x : ℝ)|)
            (spernerSignedBundle p B i b)
            (spernerSignedBundle_card_le p B hB i b) g).val : ℕ) : ℝ) *
          |(p g : ℝ)| := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [spernerSortedSlotRank_eq_descending p B hB i b g hg]
    _ = ∑ t ∈ Finset.range (m / n + 1),
          finitePrefixBest (fun g => |(p g : ℝ)|)
            (spernerSignedBundle p B i b) (t + 1) :=
      descendingSlotRank_weighted_sum_eq_prefixes
        (fun g => |(p g : ℝ)|) (spernerSignedBundle p B i b)
        (spernerSignedBundle_card_le p B hB i b)
        (spernerSignedBundle_abs_nonneg p B i b)

/-- The canonical sorted assignment attains the manuscript's full price
prefix potential for the original balanced allocation. -/
theorem spernerSortedSlotPerturbation_eq_pricePrefixPotential {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B) :
    spernerSignedSlotPerturbation p
      (spernerSortedSlotAssignment p B hB) =
      pricePrefixPotential (fun g => (p g : ℝ)) B := by
  let S := spernerSortedSlotAssignment p B hB
  have hS : S.Feasible p := spernerSortedSlotAssignment_feasible p B hB
  have hproj : S.allocation = B := spernerSortedSlotAssignment_allocation p B hB
  unfold spernerSignedSlotPerturbation pricePrefixPotential
  rw [spernerSignedSlot_sum_by_group S, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ b : Bool, ∑ g ∈ spernerSignedSlotItems S i b,
      (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(p g : ℝ)|)) =
      ∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(p g : ℝ)|)
          (spernerSignedBundle p B i b) (t + 1) := by
        apply Finset.sum_congr rfl
        intro b _
        exact spernerSortedSlot_group_price_eq_prefixes p B hB i b
    _ = signedPrefixPotential (fun g => (p g : ℝ))
          (bundle B i) (m / n) := by
      simpa only [S, spernerSortedSlotItems_eq_signedBundle,
        spernerSortedSlotAssignment_allocation] using
        (spernerSignedSlot_group_prefixes_eq_signedPotential p S hS i)

end FairDivision.FE
