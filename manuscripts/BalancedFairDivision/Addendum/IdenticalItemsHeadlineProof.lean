import BalancedFairDivision.Addendum.IdenticalApproximateRows
import BalancedFairDivision.Addendum.IdenticalRounding
import BalancedFairDivision.Addendum.IdenticalItemsThresholdLimit
import BalancedFairDivision.Addendum.IdenticalOverlapWitnessBridge
import BalancedFairDivision.Finite.PaddingArithmetic

/-! Assembly of the identical-items existence proof. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalItemsHeadlineProof

open scoped BigOperators ENat
open Set Recording
open IdenticalAugmentedRounding IdenticalItemsThresholdLimit
open FairDivision.Cake.TwoIntervalOverlap.Domain

private theorem ceilQuot_eq_upperSize {n m : ℕ} (hn : 0 < n) :
    ceilQuot m n = upperSize n m := by
  have hmod := Nat.mod_lt m hn
  have hdiv := Nat.mod_add_div m n
  have hsplit : m + n - 1 = (m % n + n - 1) + n * (m / n) := by omega
  unfold ceilQuot upperSize
  rw [hsplit, Nat.add_mul_div_left _ _ hn]
  by_cases hzero : m % n = 0
  · rw [if_pos hzero, hzero, zero_add, Nat.div_eq_of_lt (show n - 1 < n by omega), zero_add,
      add_zero]
  · have hshift : m % n + n - 1 = (m % n - 1) + n := by omega
    have hsmall : (m % n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [if_neg hzero, hshift, Nat.add_div_right _ hn, hsmall, zero_add, add_comm]

private def RoundedShape {n m d : ℕ} (A : Allocation n (m + d)) : Prop :=
  (∀ i : Fin n, (bundle A i).card = upperSize n m ∧
    (bundle A i ∩ dummyLabels m d).card ≤ 1) ∧
  ∀ i : Fin n, FairDivision.Cake.TwoIntervalOverlap.ThresholdFibers.augmentedTwoBlocks
    (projectLabel '' (bundle A i : Set (Fin (m + d))))

private theorem exists_rounded_common_threshold {n m d : ℕ} (v : Finset (Fin m) → ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ A : Allocation n (m + d), RoundedShape A ∧
      ∃ (common : ℝ) (localThreshold : Fin n → ℝ),
        (∀ i, localThreshold i ∈ identicalRestrictedDeletionJ v (bundle A i)) ∧
        ∀ i, |localThreshold i - common| ≤ ε) :
    ∃ A : Allocation n (m + d), RoundedShape A ∧
      ∃ t : ℝ, ∀ i, t ∈ identicalRestrictedDeletionJ v (bundle A i) := by
  classical
  let candidates : Finset (Allocation n (m + d)) := Finset.univ.filter RoundedShape
  let values (A : Allocation n (m + d)) (i : Fin n) : Set ℝ :=
    (fun C => v (realPart (Set.toFinite C).toFinset)) '' identicalDeletionCandidates (bundle A i)
  obtain ⟨A, hmem, t, ht⟩ := exists_common_deletion_threshold candidates
    (fun A i => sInf (values A i)) (fun A i => sSup (values A i)) (by
      intro ε hε
      obtain ⟨A, hshape, common, localThreshold, hJ, hnear⟩ := happrox ε hε
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshape⟩, common, localThreshold,
        hJ, hnear⟩)
  exact ⟨A, (Finset.mem_filter.mp hmem).2, t, ht⟩

open IdenticalApproximateRows FairDivision.Cake.TwoIntervalOverlap.ThresholdFibers IdenticalOverlapWitnessBridge
open BalancedFairDivision.Addendum.IdenticalCakeScoreBridge
open BalancedFairDivision.Addendum.IdenticalCakeOverlapColumns

private theorem restrictedWitnessFeasible_common_of_lt {n m : ℕ} (hn : 0 < n)
    (hm : n < m) (v : Finset (Fin m) → ℝ) :
    RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v) := by
  classical
  let d := n * ceilQuot m n - m
  have hceil : ceilQuot m n = upperSize n m := ceilQuot_eq_upperSize hn
  have hpadding := upperSize_padding n m hn
  have hEnough : m ≤ n * ceilQuot m n := by simpa only [hceil] using hpadding.1
  have hcount : m + d = n * ceilQuot m n := by dsimp [d]; omega
  have hcountUpper : m + d = n * upperSize n m := by simpa only [hceil] using hcount
  have hd : d < n := by simpa only [d, hceil] using hpadding.2
  have hq : 0 < upperSize n m := (by decide : 0 < 2).trans_le (upperSize_two_le_of_lt n m hn hm)
  obtain ⟨A, hshape, threshold, hthreshold⟩ := exists_rounded_common_threshold (d := d) v (by
    intro ε hε
    let η := min ε ((1 / (n : ℝ)) / 2)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hmargin : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnR
    have hη : 0 < η := lt_min hε (half_pos hmargin)
    obtain ⟨common, pieces, approx, localThreshold, matroids, hpart, hrows⟩ :=
      exists_approximate_rows hn (fun T => v (Set.toFinite T).toFinset) hη
    obtain ⟨hreal, hdummy⟩ := overlap_column_sums (m := m) hn pieces hpart
    have hJ (i : Fin n) (B : Set (Option (Fin m))) (hB : (matroids i).val.IsBase B) :
        localThreshold i ∈ projectedRestrictedJ v B := by
      rw [← overlapJ_eq_projectedRestrictedJ]
      exact (hrows i).2.2.2.1 B hB
    have hzero (i : Fin n) (hz : d = 0) : approx i none = 0 := by
      obtain ⟨_, _, _, _, _, hx⟩ := (hrows i).2.1
      rw [hx]
      change dummyValue m n = 0
      simp only [dummyValue, show n * ceilQuot m n - m = 0 from hz, Nat.cast_zero, zero_div]
    have herror (i : Fin n) :
        (∑ g, |parentOverlap m (pieces i) g - approx i g|) < 1 / (n : ℝ) :=
      ((hrows i).2.2.2.2.1.trans (min_le_right _ _)).trans_lt (half_lt_self hmargin)
    obtain ⟨A, hrounded⟩ := IdenticalRounding.exists_augmented_allocation hn hcount
      (fun i => (matroids i).val) (fun i => (matroids i).property.2.1) v localThreshold hJ
      (fun i => parentOverlap m (pieces i)) approx (fun i => (hrows i).2.2.1)
      hzero hreal hdummy herror
    refine ⟨A, ⟨fun i => ⟨(hrounded i).1.trans hceil, (hrounded i).2.1⟩,
      fun i => (matroids i).property.2.2 _ (hrounded i).2.2.1⟩,
      common, localThreshold, fun i => (hrounded i).2.2.2, fun i => ?_⟩
    exact (hrows i).2.2.2.2.2.le.trans (min_le_left _ _))
  apply restrictedWitnessFeasible_common_of_projected_overlapJ A v threshold hcountUpper hq hd
     hshape.1 hshape.2
  intro i
  rw [overlapJ_projectLabel_eq v _ (hshape.1 i).2]
  exact hthreshold i

/-- An arbitrary common valuation admits a balanced 2-connected EF[1,1] allocation
whose comparison witnesses all belong to the fixed query family. -/
theorem restrictedWitnessFeasible_common {n m : ℕ} (hn : 0 < n)
    (v : Finset (Fin m) → ℝ) : RestrictedWitnessFeasible 2 1 (fun _ : Fin n => v) := by
  by_cases hm : m ≤ n
  · exact restrictedWitnessFeasible_of_items_le_agents hn hm (by decide) (by decide)
      (fun _ : Fin n => v)
  · exact restrictedWitnessFeasible_common_of_lt hn (Nat.lt_of_not_ge hm) v

end FairDivision.BF.Addendum.IdenticalItemsHeadlineProof
