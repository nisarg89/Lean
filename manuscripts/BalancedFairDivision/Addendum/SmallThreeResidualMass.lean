import BalancedFairDivision.Addendum.SmallThreeWholePartial
import BalancedFairDivision.Addendum.SmallThreePartialOverlap
import BalancedFairDivision.Addendum.SmallThreeEncodingArithmetic

/-! Subtract the forced cores from the three equal-length rows. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision FairDivision.Topology.ConstrainedNecklace.Configuration
open HeterogeneousTwoAssembly FairDivision.Cake.NecklaceItemOverlaps SmallThreeGridModel
open SmallThreeRoundingWeights SmallThreeRoundingMasks

theorem mem_frozenCore_iff {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (g : Fin m) (s : Fin 3) :
    g ∈ frozenCore hcover s ↔ g ∉ partialItems hm F ∧ s ∈ allowedAt hm F g := by
  simp only [frozenCore, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hg, rfl⟩
    exact ⟨hg, wholeOwner_allowed hcover g⟩
  · rintro ⟨hg, hs⟩
    exact ⟨hg, (wholeOwner_unique hcover hg hs).symm⟩

theorem sum_frozenCore_card {m : ℕ} {hm : 0 < m} {F : GridFace m}
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) :
    (∑ s, (frozenCore hcover s).card) = m - (partialItems hm F).card := by
  unfold frozenCore
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]

private theorem overlap_whole_eq {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (g : Fin m) (hg : g ∉ partialItems hm F)
    (s : Fin 3) : overlap (facePoint hm F) s g = if wholeOwner hcover g = s then 1 else 0 := by
  have off (r : Fin 3) (hr : r ≠ wholeOwner hcover g) : overlap (facePoint hm F) r g = 0 := by
    exact overlap_eq_zero_of_not_allowed hm F g r (fun h => hr (wholeOwner_unique hcover hg h))
  by_cases hs : wholeOwner hcover g = s
  · rw [ite_eq_left hs, ← hs, ← sum_overlap_column (facePoint_mem_slice hm F).1 g]
    exact (Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun b _ hb => off b hb).symm
  · rw [ite_eq_right hs]
    exact off s (fun h => hs h.symm)

/-- The remaining mass is the exact row mass minus the number of forced items. -/
theorem partial_mass_eq_residual {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (s : Fin 3) :
    (∑ g ∈ partialItems hm F, overlap (facePoint hm F) s g) =
      (m : ℝ) / 3 - (frozenCore hcover s).card := by
  let P := partialItems hm F
  let L := fun g : Fin m => overlap (facePoint hm F) s g
  have hrow : ∑ g : Fin m, L g = (m : ℝ) / 3 := by
    unfold L
    rw [sum_overlap_row, (facePoint_mem_slice hm F).2 s]
    norm_num [div_eq_mul_inv]
  have hdiff : (∑ g ∈ Finset.univ \ P, L g) = (frozenCore hcover s).card := by
    calc
      _ = ∑ g ∈ Finset.univ \ P, (if wholeOwner hcover g = s then 1 else (0 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact overlap_whole_eq hm F hcover g (Finset.mem_sdiff.mp hg).2 s
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [frozenCore, P]
  have htotal : (∑ g ∈ Finset.univ \ P, L g) + (∑ g ∈ P, L g) = ∑ g : Fin m, L g :=
    Finset.sum_sdiff (Finset.subset_univ P)
  rw [hrow, hdiff] at htotal
  change (∑ g ∈ P, L g) = _
  linarith


theorem frozenCore_card_le {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (s : Fin 3) :
    (frozenCore hcover s).card ≤ m / 3 :=
  (natural_residual (partial_mass_eq_residual hm F hcover s)
    (Finset.sum_nonneg fun g _ => overlap_nonneg _ s g)).1

theorem scaled_partial_mass_eq {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (s : Fin 3) :
    (3 : ℝ) * (∑ g ∈ partialItems hm F, overlap (facePoint hm F) s g) =
      ((3 * (m / 3 - (frozenCore hcover s).card) + m % 3 : ℕ) : ℝ) :=
  (natural_residual (partial_mass_eq_residual hm F hcover s)
    (Finset.sum_nonneg fun g _ => overlap_nonneg _ s g)).2

theorem partialAllowed_nonempty_of_residue {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (hrem : m % 3 ≠ 0) (s : Fin 3) :
    (partialAllowed hm F s).Nonempty := by
  by_contra hn
  have he := Finset.not_nonempty_iff_eq_empty.mp hn
  have hscaled := scaled_partial_mass_eq hm F hcover s
  rw [← sum_overlap_partialAllowed hm F s, he, Finset.sum_empty, mul_zero] at hscaled
  have hzero : 3 * (m / 3 - (frozenCore hcover s).card) + m % 3 = 0 := by
    exact_mod_cast hscaled.symm
  omega

theorem residual_scaled_bounds {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (s : Fin 3)
    (hp : (partialAllowed hm F s).Nonempty) :
    0 < 3 * (m / 3 - (frozenCore hcover s).card) + m % 3 ∧
    3 * (m / 3 - (frozenCore hcover s).card) + m % 3 < 3 * (partialAllowed hm F s).card := by
  have hscaled := scaled_partial_mass_eq hm F hcover s
  have hlo := partial_mass_positive hm F s hp
  have hhi := partial_mass_lt_capacity hm F s hp
  constructor
  · have h : (0 : ℝ) < ((3 * (m / 3 - (frozenCore hcover s).card) + m % 3 : ℕ) : ℝ) := by
      rw [← hscaled]
      linarith
    exact_mod_cast h
  · have h : ((3 * (m / 3 - (frozenCore hcover s).card) + m % 3 : ℕ) : ℝ) <
        (3 : ℝ) * (partialAllowed hm F s).card := by
      rw [← hscaled]
      linarith
    exact_mod_cast h

theorem integer_residual_bounds {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (hrem : m % 3 = 0) (s : Fin 3)
    (hpos : (partialAllowed hm F s).Nonempty) :
    0 < m / 3 - (frozenCore hcover s).card ∧
      m / 3 - (frozenCore hcover s).card < (partialAllowed hm F s).card := by
  have hb := residual_scaled_bounds hm F hcover s hpos
  simp only [hrem, add_zero] at hb
  omega

theorem two_le_partial_capacity_of_integer {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty) (hrem : m % 3 = 0) (s : Fin 3)
    (hpos : (partialAllowed hm F s).Nonempty) : 2 ≤ (partialAllowed hm F s).card := by
  have hb := integer_residual_bounds hm F hcover hrem s hpos
  omega

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
