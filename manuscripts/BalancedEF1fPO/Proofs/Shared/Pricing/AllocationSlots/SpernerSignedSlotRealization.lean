import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPotentialUpper
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSlotPrefixLower

/-!
# The manuscript's optimal within-bundle slotting

For a balanced allocation, sort the magnitudes in each agent/sign group and
place each item in the slot matching its descending position. Every group
has at most `r+1` items, so these are valid slots. The remaining score
identity follows from the generic sorted-prefix theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- One agent's items with the selected exact rational price sign. -/
def spernerSignedBundle {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m)
    (i : Fin n) (b : Bool) : Finset (Fin m) :=
  (bundle B i).filter (fun g => spernerPriceSign p g = b)

/-- A balanced bundle has enough signed slots for each of its sign groups. -/
theorem spernerSignedBundle_card_le {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    (spernerSignedBundle p B i b).card ≤ m / n + 1 := by
  have hcard : (spernerSignedBundle p B i b).card ≤ (bundle B i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hupper : upperSize n m ≤ m / n + 1 := by
    unfold upperSize
    split_ifs <;> omega
  rcases hB i with hsmall | hlarge
  · omega
  · omega

/-- The ranked slotting obtained by sorting price magnitudes separately
within every agent and sign class of a fixed balanced allocation. -/
noncomputable def spernerSortedSlotAssignment {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B) :
    SpernerSignedSlotAssignment n m :=
  ⟨fun g =>
    (B g, spernerPriceSign p g,
      descendingSlotRank (fun h => |(p h : ℝ)|)
        (spernerSignedBundle p B (B g) (spernerPriceSign p g))
        (spernerSignedBundle_card_le p B hB (B g) (spernerPriceSign p g)) g)⟩

/-- Sorting within sign classes leaves the original allocation unchanged. -/
theorem spernerSortedSlotAssignment_allocation {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B) :
    (spernerSortedSlotAssignment p B hB).allocation = B := by
  rfl

/-- Every item enters the sign class of its exact selected price. -/
theorem spernerSortedSlotAssignment_sign {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B)
    (g : Fin m) :
    ((spernerSortedSlotAssignment p B hB).slot g).2.1 =
      spernerPriceSign p g := by
  rfl

/-- The constructed flow's agent/sign fiber is the corresponding signed
part of the original bundle. -/
theorem spernerSortedSlotItems_eq_signedBundle {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    spernerSignedSlotItems (spernerSortedSlotAssignment p B hB) i b =
      spernerSignedBundle p B i b := by
  ext g
  change (g ∈ (Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i ∧ spernerPriceSign p x = b)) ↔
    (g ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i)).filter
        (fun x => spernerPriceSign p x = b))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Price magnitudes on a signed bundle are nonnegative, as required by
sorted-prefix realization. -/
theorem spernerSignedBundle_abs_nonneg {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m)
    (i : Fin n) (b : Bool) :
    ∀ g ∈ spernerSignedBundle p B i b, 0 ≤ |(p g : ℝ)| := by
  intro g _
  exact abs_nonneg _

/-- Distinct items receive distinct slots: if their agents and signs
coincide, descending-list positions distinguish them. -/
theorem spernerSortedSlotAssignment_injective {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B) :
    Function.Injective (spernerSortedSlotAssignment p B hB).slot := by
  intro g h hgh
  have hi : B g = B h := by
    have hfirst := congrArg
      (fun s : SpernerSignedSlot n (m / n) => s.1) hgh
    exact hfirst
  have hb : spernerPriceSign p g = spernerPriceSign p h := by
    have hsign := congrArg
      (fun s : SpernerSignedSlot n (m / n) => s.2.1) hgh
    exact hsign
  let X := spernerSignedBundle p B (B h) (spernerPriceSign p h)
  have hgX : g ∈ X := by
    change g ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = B h)).filter
        (fun x => spernerPriceSign p x = spernerPriceSign p h)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩, hb⟩
  have hhX : h ∈ X := by
    change h ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = B h)).filter
        (fun x => spernerPriceSign p x = spernerPriceSign p h)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, rfl⟩, rfl⟩
  have hrank := congrArg
    (fun s : SpernerSignedSlot n (m / n) => s.2.2) hgh
  have hrankX :
      descendingSlotRank (fun x => |(p x : ℝ)|) X
        (spernerSignedBundle_card_le p B hB (B h) (spernerPriceSign p h)) g =
      descendingSlotRank (fun x => |(p x : ℝ)|) X
        (spernerSignedBundle_card_le p B hB (B h) (spernerPriceSign p h)) h := by
    simpa [spernerSortedSlotAssignment, X, hi, hb] using hrank
  exact (descendingSlotRank_injOn
    (fun x => |(p x : ℝ)|) X
    (spernerSignedBundle_card_le p B hB (B h) (spernerPriceSign p h)))
    hgX hhX hrankX

/-- The sorted slotting is feasible for the manuscript's integral flow. -/
theorem spernerSortedSlotAssignment_feasible {n m : ℕ}
    (p : Fin m → ℚ) (B : Allocation n m) (hB : IsBalanced B) :
    (spernerSortedSlotAssignment p B hB).Feasible p := by
  exact ⟨spernerSortedSlotAssignment_injective p B hB,
    spernerSortedSlotAssignment_sign p B hB,
    by simpa only [spernerSortedSlotAssignment_allocation] using hB⟩

end FairDivision.FE
