import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotRecordedSign
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerSignedSlotPotentialUpper
import FairDivision.Computation.Optimization.Convexity.SignedPrefixSplit

/-!
# Signed-slot prefix upper bound with recorded weak price signs

At zero price the manuscript's closed witness polyhedron retains either
recorded sign. A zero-magnitude item can therefore move from the canonical
nonnegative group to the recorded negative group without changing any
finite-prefix maximum. This module proves that the existing ranked-slot
upper bound continues to hold under the recorded-sign feasibility notion.
The matching sorted realization and the full max-flow dual region are later
obligations.

Compiled with a focused standard-axiom audit (2026-10-31).
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Away from zero, weak price-sign compatibility uniquely determines the
same sign as the pointwise canonical tie rule. -/
theorem spernerRecordedSign_eq_canonical_of_ne_zero {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ)
    (h : SpernerRecordedSignCompatible sign price)
    (g : Fin m) (hne : price g ≠ 0) :
    sign g = spernerPriceSign price g := by
  by_cases hs : sign g
  · have hp : 0 ≤ price g := by simpa [SpernerRecordedSignCompatible, hs] using h g
    simp [hs, spernerPriceSign, hp]
  · have hp : price g ≤ 0 := by simpa [SpernerRecordedSignCompatible, hs] using h g
    have hneg : ¬ 0 ≤ price g := by
      intro hnonneg
      exact hne (le_antisymm hp hnonneg)
    simp [hs, spernerPriceSign, hneg]

/-- Filtering either sign group to strictly positive price magnitude removes
exactly the zero-price tie discrepancy. -/
theorem spernerRecordedSign_positiveMagnitude_group_eq {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ)
    (h : SpernerRecordedSignCompatible sign price)
    (X : Finset (Fin m)) (b : Bool) :
    ((X.filter (fun g => sign g = b)).filter
      (fun g => 0 < |(price g : ℝ)|)) =
    ((X.filter (fun g => spernerPriceSign price g = b)).filter
      (fun g => 0 < |(price g : ℝ)|)) := by
  ext g
  constructor
  · intro hg
    obtain ⟨hgroup, hpos⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgX, hgb⟩ := Finset.mem_filter.mp hgroup
    have hne : price g ≠ 0 := by
      intro hz
      simp [hz] at hpos
    have heq := spernerRecordedSign_eq_canonical_of_ne_zero sign price h g hne
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hgX, heq.symm.trans hgb⟩, hpos⟩
  · intro hg
    obtain ⟨hgroup, hpos⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgX, hgb⟩ := Finset.mem_filter.mp hgroup
    have hne : price g ≠ 0 := by
      intro hz
      simp [hz] at hpos
    have heq := spernerRecordedSign_eq_canonical_of_ne_zero sign price h g hne
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hgX, heq.trans hgb⟩, hpos⟩

/-- Each prefix envelope is invariant under reassignment of zero-price
items between the two recorded sign classes. -/
theorem spernerRecordedSign_prefix_eq_canonical {m : ℕ}
    (sign : Fin m → Bool) (price : Fin m → ℚ)
    (h : SpernerRecordedSignCompatible sign price)
    (X : Finset (Fin m)) (b : Bool) (k : ℕ) :
    finitePrefixBest (fun g => |(price g : ℝ)|)
        (X.filter (fun g => sign g = b)) k =
      finitePrefixBest (fun g => |(price g : ℝ)|)
        (X.filter (fun g => spernerPriceSign price g = b)) k := by
  calc
    finitePrefixBest (fun g => |(price g : ℝ)|)
        (X.filter (fun g => sign g = b)) k =
      finitePrefixBest (fun g => |(price g : ℝ)|)
        ((X.filter (fun g => sign g = b)).filter
          (fun g => 0 < |(price g : ℝ)|)) k :=
        finitePrefixBest_eq_filter_pos
          (fun g => |(price g : ℝ)|)
          (X.filter (fun g => sign g = b)) k
    _ = finitePrefixBest (fun g => |(price g : ℝ)|)
        ((X.filter (fun g => spernerPriceSign price g = b)).filter
          (fun g => 0 < |(price g : ℝ)|)) k := by
      rw [spernerRecordedSign_positiveMagnitude_group_eq sign price h X b]
    _ = finitePrefixBest (fun g => |(price g : ℝ)|)
        (X.filter (fun g => spernerPriceSign price g = b)) k :=
        (finitePrefixBest_eq_filter_pos
          (fun g => |(price g : ℝ)|)
          (X.filter (fun g => spernerPriceSign price g = b)) k).symm

/-- Recorded-sign feasibility identifies the flow's two fibers with the
fixed-sign filters of its projected allocation. -/
theorem spernerRecordedSlotItems_eq_signBundle {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool) (hS : S.FeasibleForSign sign)
    (i : Fin n) (b : Bool) :
    spernerSignedSlotItems S i b =
      (bundle S.allocation i).filter (fun g => sign g = b) := by
  ext g
  constructor
  · intro hg
    obtain ⟨_, hi, hs⟩ := Finset.mem_filter.mp hg
    have hb : g ∈ bundle S.allocation i := by
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    exact Finset.mem_filter.mpr ⟨hb, (hS.2.1 g).symm.trans hs⟩
  · intro hg
    obtain ⟨hb, hsg⟩ := Finset.mem_filter.mp hg
    have hi : (S.slot g).1 = i := by
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hb
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ g, hi, (hS.2.1 g).trans hsg⟩

/-- The signed group rank map remains injective when sign feasibility is
recorded independently of current prices. -/
theorem spernerRecordedSlotRank_injOn {n m : ℕ}
    (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool) (hS : S.FeasibleForSign sign)
    (i : Fin n) (b : Bool) :
    ((spernerSignedSlotItems S i b : Finset (Fin m)) : Set (Fin m)).InjOn
      (fun g => (S.slot g).2.2) := by
  intro g hg t ht hrank
  have hgi : (S.slot g).1 = i := (Finset.mem_filter.mp hg).2.1
  have hti : (S.slot t).1 = i := (Finset.mem_filter.mp ht).2.1
  have hgb : (S.slot g).2.1 = b := (Finset.mem_filter.mp hg).2.2
  have htb : (S.slot t).2.1 = b := (Finset.mem_filter.mp ht).2.2
  apply hS.1
  apply Prod.ext
  · exact hgi.trans hti.symm
  · apply Prod.ext
    · exact hgb.trans htb.symm
    · exact hrank

/-- A fixed sign group's ranked price score is bounded by its own finite
prefix envelope, using only unit slot capacities. -/
theorem spernerRecordedSlot_group_price_le_prefixes {n m : ℕ}
    (price : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool) (hS : S.FeasibleForSign sign)
    (i : Fin n) (b : Bool) :
    (∑ g ∈ spernerSignedSlotItems S i b,
      (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(price g : ℝ)|)) ≤
      ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(price g : ℝ)|)
          (spernerSignedSlotItems S i b) (t + 1) := by
  exact slotRank_weighted_sum_le_prefixes
    (fun g => |(price g : ℝ)|) (spernerSignedSlotItems S i b)
    (fun g => (S.slot g).2.2)
    (spernerRecordedSlotRank_injOn S sign hS i b)

/-- The sum of the two recorded sign-group envelopes is the manuscript's
signed price-prefix potential, even when a zero item is recorded negative. -/
theorem spernerRecordedSlot_group_prefixes_eq_signedPotential {n m : ℕ}
    (price : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (hS : S.FeasibleForSign sign) (i : Fin n) :
    (∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
      finitePrefixBest (fun g => |(price g : ℝ)|)
        (spernerSignedSlotItems S i b) (t + 1)) =
      signedPrefixPotential (fun g => (price g : ℝ))
        (bundle S.allocation i) (m / n) := by
  rw [signedPrefixPotential_eq_sign_groups]
  simp only [Fintype.sum_bool]
  rw [spernerRecordedSlotItems_eq_signBundle S sign hS i true,
    spernerRecordedSlotItems_eq_signBundle S sign hS i false]
  simp_rw [spernerRecordedSign_prefix_eq_canonical sign price hprice
    (bundle S.allocation i)]
  have htrue :
      (bundle S.allocation i).filter
          (fun g => spernerPriceSign price g = true) =
        (bundle S.allocation i).filter
          (fun g => 0 ≤ (price g : ℝ)) := by
    ext g
    simp [spernerPriceSign]
  have hfalse :
      (bundle S.allocation i).filter
          (fun g => spernerPriceSign price g = false) =
        (bundle S.allocation i).filter
          (fun g => (price g : ℝ) < 0) := by
    ext g
    simp [spernerPriceSign, not_le]
  rw [htrue, hfalse, ← Finset.sum_add_distrib]

/-- Any fixed feasible recorded-sign slotting has no greater price-prefix
perturbation than its projected balanced allocation. -/
theorem spernerRecordedSlotPerturbation_le_pricePrefixPotential {n m : ℕ}
    (price : Fin m → ℚ) (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (hS : S.FeasibleForSign sign) :
    spernerSignedSlotPerturbation price S ≤
      pricePrefixPotential (fun g => (price g : ℝ)) S.allocation := by
  unfold spernerSignedSlotPerturbation pricePrefixPotential
  rw [spernerSignedSlot_sum_by_group S]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  calc
    (∑ b : Bool, ∑ g ∈ spernerSignedSlotItems S i b,
        (((m / n + 1 - (S.slot g).2.2.val : ℕ) : ℝ) * |(price g : ℝ)|)) ≤
      ∑ b : Bool, ∑ t ∈ Finset.range (m / n + 1),
        finitePrefixBest (fun g => |(price g : ℝ)|)
          (spernerSignedSlotItems S i b) (t + 1) := by
        apply Finset.sum_le_sum
        intro b _
        exact spernerRecordedSlot_group_price_le_prefixes price S sign hS i b
    _ = signedPrefixPotential (fun g => (price g : ℝ))
          (bundle S.allocation i) (m / n) :=
      spernerRecordedSlot_group_prefixes_eq_signedPotential
        price S sign hprice hS i

/-- Forward score/prefix bridge for the manuscript's weak sign rows. -/
theorem spernerRecordedSlotScore_cast_le_balancedScore {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (alpha : Fin n → ℚ)
    (price : Fin m → ℚ) (eps : ℚ) (heps : 0 ≤ eps)
    (S : SpernerSignedSlotAssignment n m)
    (sign : Fin m → Bool)
    (hprice : SpernerRecordedSignCompatible sign price)
    (hS : S.FeasibleForSign sign) :
    (spernerSignedSlotScore v alpha price eps S : ℝ) ≤
      balancedScore (fun i g => (v i g : ℝ))
        (fun i => (alpha i : ℝ)) (fun g => (price g : ℝ))
        (eps : ℝ) S.allocation := by
  rw [spernerSignedSlotScore_cast_eq_welfare]
  unfold balancedScore
  have hepsReal : (0 : ℝ) ≤ (eps : ℝ) := by exact_mod_cast heps
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      (spernerRecordedSlotPerturbation_le_pricePrefixPotential
        price S sign hprice hS) hepsReal) _

end FairDivision.FE
