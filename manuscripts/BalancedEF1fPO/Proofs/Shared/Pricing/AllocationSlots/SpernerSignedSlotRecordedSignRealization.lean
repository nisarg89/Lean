import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSignBridge
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPotentialExact

/-!
# Sorted signed slots for a recorded closed sign region

The manuscript keeps one sign choice fixed across its closed witness polyhedron.
For any balanced allocation and any such choice, rank the items in each
agent/sign fiber by absolute price. The sign may disagree with the canonical
pointwise tie convention only on zero-price items; the prefix identity in
`SpernerSignedSlotRecordedSignBridge` proves that these ties do not alter the
score. This is the converse to the recorded-sign upper bound.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The items of one balanced bundle bearing a fixed recorded sign. -/
def spernerRecordedSignedBundle {n m : ℕ}
    (sign : Fin m → Bool) (B : Allocation n m)
    (i : Fin n) (b : Bool) : Finset (Fin m) :=
  (bundle B i).filter (fun g => sign g = b)

/-- Every recorded-sign fiber fits the manuscript's `r+1` signed slots. -/
theorem spernerRecordedSignedBundle_card_le {n m : ℕ}
    (sign : Fin m → Bool) (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    (spernerRecordedSignedBundle sign B i b).card ≤ m / n + 1 := by
  have hcard : (spernerRecordedSignedBundle sign B i b).card ≤
      (bundle B i).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hupper : upperSize n m ≤ m / n + 1 := by
    unfold upperSize
    split_ifs <;> omega
  rcases hB i with hsmall | hlarge
  · omega
  · omega

/-- Within each agent/sign fiber, use the descending magnitude rank. -/
noncomputable def spernerRecordedSortedSlotAssignment {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B) :
    SpernerSignedSlotAssignment n m :=
  ⟨fun g =>
    (B g, sign g,
      descendingSlotRank (fun h => |(price h : ℝ)|)
        (spernerRecordedSignedBundle sign B (B g) (sign g))
        (spernerRecordedSignedBundle_card_le sign B hB (B g) (sign g)) g)⟩

/-- Recorded sorting leaves the allocation unchanged. -/
theorem spernerRecordedSortedSlotAssignment_allocation {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B) :
    (spernerRecordedSortedSlotAssignment price sign B hB).allocation = B := by
  rfl

/-- The constructed slotting uses precisely the prescribed sign on each item. -/
theorem spernerRecordedSortedSlotAssignment_sign {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B) (g : Fin m) :
    ((spernerRecordedSortedSlotAssignment price sign B hB).slot g).2.1 =
      sign g := by
  rfl

/-- The constructed slot fiber is the corresponding fixed-sign bundle. -/
theorem spernerRecordedSortedSlotItems_eq_bundle {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    spernerSignedSlotItems
      (spernerRecordedSortedSlotAssignment price sign B hB) i b =
      spernerRecordedSignedBundle sign B i b := by
  ext g
  change (g ∈ (Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i ∧ sign x = b)) ↔
    (g ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i)).filter (fun x => sign x = b))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Descending ranks distinguish all items of a fixed agent/sign fiber. -/
theorem spernerRecordedSortedSlotAssignment_injective {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B) :
    Function.Injective
      (spernerRecordedSortedSlotAssignment price sign B hB).slot := by
  intro g h hgh
  have hi : B g = B h := by
    have hfirst := congrArg
      (fun s : SpernerSignedSlot n (m / n) => s.1) hgh
    exact hfirst
  have hb : sign g = sign h := by
    have hsign := congrArg
      (fun s : SpernerSignedSlot n (m / n) => s.2.1) hgh
    exact hsign
  let X := spernerRecordedSignedBundle sign B (B h) (sign h)
  have hgX : g ∈ X := by
    change g ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = B h)).filter (fun x => sign x = sign h)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, hi⟩, hb⟩
  have hhX : h ∈ X := by
    change h ∈ ((Finset.univ : Finset (Fin m)).filter
      (fun x => B x = B h)).filter (fun x => sign x = sign h)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ h, rfl⟩, rfl⟩
  have hrank := congrArg
    (fun s : SpernerSignedSlot n (m / n) => s.2.2) hgh
  have hrankX :
      descendingSlotRank (fun x => |(price x : ℝ)|) X
        (spernerRecordedSignedBundle_card_le sign B hB (B h) (sign h)) g =
      descendingSlotRank (fun x => |(price x : ℝ)|) X
        (spernerRecordedSignedBundle_card_le sign B hB (B h) (sign h)) h := by
    simpa [spernerRecordedSortedSlotAssignment, X, hi, hb] using hrank
  exact (descendingSlotRank_injOn
    (fun x => |(price x : ℝ)|) X
    (spernerRecordedSignedBundle_card_le sign B hB (B h) (sign h)))
    hgX hhX hrankX

/-- The constructed slotting obeys unit capacities and the fixed sign rows. -/
theorem spernerRecordedSortedSlotAssignment_feasibleForSign {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B) :
    (spernerRecordedSortedSlotAssignment price sign B hB).FeasibleForSign
      sign := by
  exact ⟨spernerRecordedSortedSlotAssignment_injective price sign B hB,
    spernerRecordedSortedSlotAssignment_sign price sign B hB,
    by simpa only [spernerRecordedSortedSlotAssignment_allocation] using hB⟩

/-- On a fixed-sign bundle, the constructed slot rank is its descending
magnitude-list position. -/
theorem spernerRecordedSortedSlotRank_eq_descending {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) (g : Fin m)
    (hg : g ∈ spernerRecordedSignedBundle sign B i b) :
    ((spernerRecordedSortedSlotAssignment price sign B hB).slot g).2.2 =
      descendingSlotRank (fun x => |(price x : ℝ)|)
        (spernerRecordedSignedBundle sign B i b)
        (spernerRecordedSignedBundle_card_le sign B hB i b) g := by
  have hi : B g = i := by
    have hbundle := (Finset.mem_filter.mp hg).1
    change g ∈ (Finset.univ : Finset (Fin m)).filter
      (fun x => B x = i) at hbundle
    exact (Finset.mem_filter.mp hbundle).2
  have hb : sign g = b := (Finset.mem_filter.mp hg).2
  simp [spernerRecordedSortedSlotAssignment, hi, hb]

/-- Each sorted fixed-sign fiber attains all its prefix maxima at once. -/
theorem spernerRecordedSortedSlot_group_price_eq_prefixes {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (B : Allocation n m) (hB : IsBalanced B)
    (i : Fin n) (b : Bool) :
    (∑ g ∈ spernerSignedSlotItems
        (spernerRecordedSortedSlotAssignment price sign B hB) i b,
      (((m / n + 1 -
        ((spernerRecordedSortedSlotAssignment price sign B hB).slot g).2.2.val
          : ℕ) : ℝ) * |(price g : ℝ)|)) =
      ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(price g : ℝ)|)
          (spernerRecordedSignedBundle sign B i b) (t + 1) := by
  rw [spernerRecordedSortedSlotItems_eq_bundle]
  calc
    (∑ g ∈ spernerRecordedSignedBundle sign B i b,
      (((m / n + 1 -
        ((spernerRecordedSortedSlotAssignment price sign B hB).slot g).2.2.val
          : ℕ) : ℝ) * |(price g : ℝ)|)) =
      ∑ g ∈ spernerRecordedSignedBundle sign B i b,
        ((m / n + 1 -
          (descendingSlotRank (fun x => |(price x : ℝ)|)
            (spernerRecordedSignedBundle sign B i b)
            (spernerRecordedSignedBundle_card_le sign B hB i b) g).val
              : ℕ) : ℝ) * |(price g : ℝ)| := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [spernerRecordedSortedSlotRank_eq_descending
          price sign B hB i b g hg]
    _ = ∑ t ∈ Finset.range (m / n + 1),
          finitePrefixBest (fun g => |(price g : ℝ)|)
            (spernerRecordedSignedBundle sign B i b) (t + 1) := by
      apply descendingSlotRank_weighted_sum_eq_prefixes
        (fun g => |(price g : ℝ)|)
        (spernerRecordedSignedBundle sign B i b)
        (spernerRecordedSignedBundle_card_le sign B hB i b)
      intro g _
      exact abs_nonneg _

/-- Sorting the fixed-sign fibers exactly realizes the manuscript's price
prefix potential, including when a recorded negative price becomes zero. -/
theorem spernerRecordedSortedSlotPerturbation_eq_pricePrefixPotential {n m : ℕ}
    (price : Fin m → ℚ) (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (B : Allocation n m) (hB : IsBalanced B) :
    spernerSignedSlotPerturbation price
      (spernerRecordedSortedSlotAssignment price sign B hB) =
      pricePrefixPotential (fun g => (price g : ℝ)) B := by
  let S := spernerRecordedSortedSlotAssignment price sign B hB
  have hS : S.FeasibleForSign sign :=
    spernerRecordedSortedSlotAssignment_feasibleForSign price sign B hB
  unfold spernerSignedSlotPerturbation pricePrefixPotential
  rw [spernerSignedSlot_sum_by_group S, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ b : Bool, ∑ g ∈ spernerSignedSlotItems S i b,
      (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(price g : ℝ)|)) =
      ∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(price g : ℝ)|)
          (spernerRecordedSignedBundle sign B i b) (t + 1) := by
        apply Finset.sum_congr rfl
        intro b _
        exact spernerRecordedSortedSlot_group_price_eq_prefixes
          price sign B hB i b
    _ = signedPrefixPotential (fun g => (price g : ℝ))
          (bundle B i) (m / n) := by
      simpa only [S, spernerRecordedSortedSlotItems_eq_bundle,
        spernerRecordedSortedSlotAssignment_allocation] using
        (spernerRecordedSlot_group_prefixes_eq_signedPotential
          price S sign hprice hS i)

/-- Fixed-sign sorted slots achieve the balanced score exactly. -/
theorem spernerRecordedSortedSlotScore_cast_eq_balancedScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (B : Allocation n m) (hB : IsBalanced B) :
    (spernerSignedSlotScore v alpha price eps
      (spernerRecordedSortedSlotAssignment price sign B hB) : ℝ) =
      balancedScore (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
        (eps : ℝ) B := by
  rw [spernerSignedSlotScore_cast_eq_welfare]
  rw [spernerRecordedSortedSlotAssignment_allocation,
    spernerRecordedSortedSlotPerturbation_eq_pricePrefixPotential
      price sign hprice B hB]
  rfl

/-- Exact signed-slot/prefix bridge in a closed recorded-sign region. -/
def SpernerRecordedSlotPrefixBridge {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ)
    (sign : Fin m → Bool) : Prop :=
  (∀ S : SpernerSignedSlotAssignment n m,
    S.FeasibleForSign sign →
      (spernerSignedSlotScore v alpha price eps S : ℝ) ≤
        balancedScore (fun i g => (v i g : ℝ))
          (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
          (eps : ℝ) S.allocation) ∧
  (∀ B : Allocation n m, IsBalanced B →
    ∃ S : SpernerSignedSlotAssignment n m,
      S.FeasibleForSign sign ∧ S.allocation = B ∧
        balancedScore (fun i g => (v i g : ℝ))
          (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
          (eps : ℝ) B ≤
            (spernerSignedSlotScore v alpha price eps S : ℝ))

/-- Nonnegative perturbation suffices for the recorded-sign bridge. -/
theorem spernerRecordedSlotPrefixBridge_of_nonneg {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price) :
    SpernerRecordedSlotPrefixBridge v alpha price eps sign := by
  constructor
  · intro S hS
    exact spernerRecordedSlotScore_cast_le_balancedScore
      v alpha price eps heps S sign hprice hS
  · intro B hB
    refine ⟨spernerRecordedSortedSlotAssignment price sign B hB,
      spernerRecordedSortedSlotAssignment_feasibleForSign price sign B hB,
      spernerRecordedSortedSlotAssignment_allocation price sign B hB, ?_⟩
    rw [spernerRecordedSortedSlotScore_cast_eq_balancedScore
      v alpha price eps sign hprice B hB]

/-- A maximum over fixed-sign slot assignments projects to the manuscript's
balanced-score maximum at every price satisfying the weak sign rows. -/
theorem spernerRecordedSlot_max_implies_scoreMax {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (S : SpernerSignedSlotAssignment n m)
    (hS : S.FeasibleForSign sign)
    (hmax : ∀ T : SpernerSignedSlotAssignment n m,
      T.FeasibleForSign sign →
        spernerSignedSlotScore v alpha price eps T ≤
          spernerSignedSlotScore v alpha price eps S) :
    IsScoreMax (fun i g => (v i g : ℝ))
      (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
      (eps : ℝ) S.allocation := by
  have hbridge := spernerRecordedSlotPrefixBridge_of_nonneg
    v alpha price eps heps sign hprice
  refine ⟨hS.2.2, ?_⟩
  intro B hB
  obtain ⟨T, hT, hproj, hrealize⟩ := hbridge.2 B hB
  have hopt := hmax T hT
  have hoptReal :
      (spernerSignedSlotScore v alpha price eps T : ℝ) ≤
        (spernerSignedSlotScore v alpha price eps S : ℝ) := by
    exact_mod_cast hopt
  exact hrealize.trans (hoptReal.trans (hbridge.1 S hS))

end FairDivision.FE
