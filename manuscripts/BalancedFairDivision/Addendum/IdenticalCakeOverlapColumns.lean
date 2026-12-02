import BalancedFairDivision.Addendum.IdenticalCakeOverlapInvariant
import BalancedFairDivision.Addendum.CakeGridPlanExistence
import BalancedFairDivision.Addendum.IdenticalDummyBasisLift

/-! Column totals of the overlap matrix of an actual balanced physical cake partition. -/

set_option autoImplicit false

namespace BalancedFairDivision.Addendum.IdenticalCakeOverlapColumns

open scoped BigOperators
open CakeIdenticalExistence CakeFeasibilityClosed CakeGridPlanExistence CakePhysicalPieces
open IdenticalCakeScoreBridge IdenticalCakeOverlapInvariant IdenticalHeadlineOverlapDomain
open IdenticalDummyBasisLift
open FairDivision.BF.Addendum.IdenticalHeadlineOverlapEndpoints

/-- Each real item is covered exactly once; the unsplit dummy has total mass `n*q - m`. -/
theorem overlap_column_sums {m n : ℕ} (hn : 0 < n) (pieces : Fin n → Parent n 1)
    (hp : IsPartition (wholeCake hn) (fun i => project (pieces i))) :
    (∀ g : Fin m, (∑ i, parentOverlap m (pieces i) (some g)) = 1) ∧
      (∑ i, parentOverlap m (pieces i) none) = ((n * ceilQuot m n - m : ℕ) : ℝ) := by
  classical
  constructor
  · intro g
    obtain ⟨slots, _, labels, cuts, _, hstart, hfinish, _, hscore⟩ := exists_labeled_slots hn pieces hp
    let clip : ℝ → ℝ := fun x => clipCell g.val ((m : ℝ) * x)
    let increment : Fin slots → ℝ := fun slot => clip (cuts slot.succ) - clip (cuts slot.castSucc)
    have hoverlap (i : Fin n) : endpointScore clip (pieces i).val.val =
        parentOverlap m (pieces i) (some g) := by
      rw [endpointScore, Fin.sum_univ_two] <;> rfl
    have hfirst : clip 0 = 0 := by
      simp only [clip, clipCell, mul_zero, zero_sub]
      exact max_eq_left ((min_le_right _ _).trans (neg_nonpos.mpr (Nat.cast_nonneg _)))
    have hlast : clip 1 = 1 := by
      have hg : (g.val : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt g.isLt
      have h' : (1 : ℝ) ≤ (m : ℝ) - g.val := by linarith
      simp only [clip, clipCell, mul_one, min_eq_left h', max_eq_right zero_le_one]
    have htel : (∑ slot, increment slot) = clip (cuts (Fin.last slots)) - clip (cuts 0) := by
      let F : Fin (slots + 1) → ℝ := fun j => clip (cuts j)
      change (∑ j : Fin slots, (F j.succ - F j.castSucc)) = F (Fin.last slots) - F 0
      rw [Finset.sum_sub_distrib]
      linarith [Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]
    calc
      (∑ i, parentOverlap m (pieces i) (some g)) = ∑ i, ∑ slot ∈ ownedSlots labels i, increment slot :=
        Finset.sum_congr rfl (fun i _ => ((hscore clip i).trans (hoverlap i)).symm)
      _ = ∑ slot, increment slot := by
        unfold ownedSlots
        exact Finset.sum_fiberwise_of_maps_to (by simp) increment
      _ = 1 := by rw [htel, hfinish, hstart, hlast, hfirst, sub_zero]
  · change (∑ _ : Fin n, dummyValue m n) = _
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      dummyValue, ← mul_div_assoc, mul_div_cancel_left₀ _ hn']

/-- After splitting the dummy into its parallel copies, every column sums to one.
If `d = 0`, there are no dummy columns. -/
theorem split_overlap_column_sums {m n : ℕ} (hn : 0 < n) (pieces : Fin n → Parent n 1)
    (hp : IsPartition (wholeCake hn) (fun i => project (pieces i))) :
    ∀ item : Fin m ⊕ Fin (n * ceilQuot m n - m),
      (∑ i, splitWeights (n * ceilQuot m n - m) (parentOverlap m (pieces i)) item) = 1 := by
  obtain ⟨hreal, hdummy⟩ := overlap_column_sums (m := m) hn pieces hp
  intro item
  rcases item with g | copy
  · exact hreal g
  · let d := n * ceilQuot m n - m
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt copy.isLt).ne'
    change (∑ i, parentOverlap m (pieces i) none / (d : ℝ)) = 1
    rw [← Finset.sum_div, hdummy, div_self hd]

private theorem overlap_mem {m n : ℕ} (p : Parent n 1) : parentOverlap m p ∈ overlapDomain m n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := p.val.property
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlen : (p.val.val.2.1 - p.val.val.1) + (p.val.val.2.2.2 - p.val.val.2.2.1) =
      (1 : ℝ) / n := by
    simpa only [fixedLength, Set.mem_ofPred_eq, endpointLength, Nat.cast_one] using p.property
  refine ⟨_, _, _, _, ⟨mul_nonneg hm h0, mul_le_mul_of_nonneg_left h1 hm,
    mul_le_mul_of_nonneg_left h2 hm, mul_le_mul_of_nonneg_left h3 hm, ?_, ?_⟩, rfl⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h4 hm
  · rw [← mul_sub, ← mul_sub, ← mul_add, hlen, ← mul_div_assoc, mul_one]

/-- Apply the identical-cake endpoint theorem to a selector score. The returned rows lie in the
selector domain, share a score, and meet the split column hypothesis of rank-cover rounding. -/
theorem exists_equal_score_overlap_columns {m n : ℕ} (hn : 0 < n)
    (f : (Option (Fin m) → ℝ) → ℝ) (hf : ContinuousOn f (overlapDomain m n)) :
    ∃ (threshold : ℝ) (pieces : Fin n → Parent n 1),
      IsPartition (wholeCake hn) (fun i => project (pieces i)) ∧
      (∀ i, parentOverlap m (pieces i) ∈ overlapDomain m n ∧
        f (parentOverlap m (pieces i)) = threshold) ∧
      ∀ item : Fin m ⊕ Fin (n * ceilQuot m n - m),
        (∑ i, splitWeights (n * ceilQuot m n - m) (parentOverlap m (pieces i)) item) = 1 := by
  obtain ⟨score, hcont, hscore⟩ := exists_endpoint_continuous_score f hf
    (fun first second h => congrArg f (parentOverlap_eq_of_project_eq h))
  obtain ⟨threshold, children, hp, hvalue⟩ := cake_identical_of_endpoint_continuous hn score hcont
  choose pieces hpieces using fun i => (project_quotient n 1).surjective (children i)
  have hp' : IsPartition (wholeCake hn) (fun i => project (pieces i)) := by
    simpa only [hpieces] using hp
  refine ⟨threshold, pieces, hp', fun i => ⟨overlap_mem (pieces i), ?_⟩,
    split_overlap_column_sums (m := m) hn pieces hp'⟩
  rw [← hscore (pieces i), hpieces i, hvalue i]

end BalancedFairDivision.Addendum.IdenticalCakeOverlapColumns
