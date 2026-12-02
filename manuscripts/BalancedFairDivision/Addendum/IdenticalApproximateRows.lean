import BalancedFairDivision.Addendum.IdenticalCakeOverlapColumns
import FairDivision.Topology.ApproximateGraphSelection
import FairDivision.Cake.TwoIntervalOverlap.ThresholdFibers

/-! Approximate overlap rows selected along an actual equal-score cake division. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.IdenticalApproximateRows

open scoped BigOperators
open Set
open FairDivision.Topology.ApproximateGraphSelection FairDivision.Cake.TwoIntervalOverlap.ThresholdFibers
open BalancedFairDivision.Addendum
open CakeFeasibilityClosed CakeIdenticalExistence IdenticalCakeScoreBridge IdenticalCakeOverlapColumns
open FairDivision.Cake.TwoIntervalOverlap.Domain FairDivision.Cake.TwoIntervalOverlap.ThresholdCompactness
open FairDivision.Matroid.SmallRankThresholds
open FairDivision.Matroid.ThresholdGraph.Admissibility (Admissible)

/-- For each agent, an admissible matroid witnesses an overlap row in its basis polytope.
The row is within the requested ℓ¹ tolerance of the cake overlap row, and the local threshold
is within that tolerance of the common cake score and lies in every basis deletion interval. -/
theorem exists_approximate_rows {m n : ℕ} (hn : 0 < n) (value : Set (Fin m) → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (common : ℝ) (pieces : Fin n → Parent n 1)
      (approx : Fin n → Option (Fin m) → ℝ) (localThreshold : Fin n → ℝ)
      (matroid : Fin n → Admissible augmentedTwoBlocks (ceilQuot m n)),
      IsPartition (wholeCake hn) (fun i => project (pieces i)) ∧
      ∀ i : Fin n,
        parentOverlap m (pieces i) ∈ overlapDomain m n ∧
        approx i ∈ overlapDomain m n ∧
        approx i ∈ basisPolytope (matroid i).val ∧
        (∀ B : Set (Option (Fin m)), (matroid i).val.IsBase B →
          localThreshold i ∈ overlapJ value B) ∧
        (∑ g, |parentOverlap m (pieces i) g - approx i g|) ≤ η ∧
        |localThreshold i - common| < η := by
  classical
  let ε := η / ((m : ℝ) + 1)
  have hsize : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden : 0 < (m : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hsize
  have hε : 0 < ε := div_pos hη hden
  have hεle : ε ≤ η := (div_le_iff₀ hden).2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsize hη.le)
  have hconvex (x : Option (Fin m) → ℝ) :
      Convex ℝ {t : ℝ | (x, t) ∈ overlapGraph m n value} := by
    by_cases hx : x ∈ overlapDomain m n
    · obtain ⟨lo, hi, _, heq⟩ := overlapGraph_fiber_eq_Icc hn value hx
      rw [heq]
      exact convex_Icc lo hi
    · have hempty : {t : ℝ | (x, t) ∈ overlapGraph m n value} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨_, ⟨hdom, _⟩, _⟩ := Set.mem_iUnion.mp ht
        exact hx hdom
      rw [hempty]
      exact convex_empty
  have hnonempty (x : Option (Fin m) → ℝ) (hx : x ∈ overlapDomain m n) :
      ∃ t, (x, t) ∈ overlapGraph m n value := by
    obtain ⟨lo, hi, hle, heq⟩ := overlapGraph_fiber_eq_Icc hn value hx
    refine ⟨lo, ?_⟩
    change lo ∈ {t : ℝ | (x, t) ∈ overlapGraph m n value}
    rw [heq]
    exact ⟨le_rfl, hle⟩
  obtain ⟨f, hf, hselect⟩ := exists_continuous_approx_selector (overlapDomain_isCompact m n)
    (overlapGraph_isCompact m n value) hconvex hnonempty hε
  obtain ⟨common, pieces, hpartition, hscore, _⟩ := exists_equal_score_overlap_columns hn f hf
  have hrow (i : Fin n) : ∃ (x : Option (Fin m) → ℝ) (t : ℝ)
      (M : Admissible augmentedTwoBlocks (ceilQuot m n)),
      x ∈ overlapDomain m n ∧ x ∈ basisPolytope M.val ∧
        (∀ B : Set (Option (Fin m)), M.val.IsBase B → t ∈ overlapJ value B) ∧
        (∑ g, |parentOverlap m (pieces i) g - x g|) ≤ η ∧ |t - common| < η := by
    let y := parentOverlap m (pieces i)
    have hy := hselect y (hscore i).1
    rw [(hscore i).2] at hy
    obtain ⟨⟨x, t⟩, hmem, hnear⟩ := Metric.mem_thickening_iff.mp hy
    obtain ⟨M, ⟨hdom, hpoly⟩, hJ⟩ := Set.mem_iUnion.mp hmem
    rw [Prod.dist_eq] at hnear
    have hxy : dist y x < ε := (le_max_left _ _).trans_lt hnear
    have hct : dist common t < ε := (le_max_right _ _).trans_lt hnear
    refine ⟨x, t, M, hdom, hpoly, hJ, ?_, ?_⟩
    · calc
        (∑ g, |y g - x g|) ≤ ∑ _g : Option (Fin m), ε := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist y x g).trans hxy.le
        _ = ((m : ℝ) + 1) * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        _ = η := by rw [show ε = η / ((m : ℝ) + 1) from rfl, ← mul_div_assoc,
          mul_div_cancel_left₀ _ hden.ne']
    · rw [abs_sub_comm, ← Real.dist_eq]
      exact hct.trans_le hεle
  choose approx localThreshold matroid hdom hpoly hJ herror hlocal using hrow
  exact ⟨common, pieces, approx, localThreshold, matroid, hpartition,
    fun i => ⟨(hscore i).1, hdom i, hpoly i, hJ i, herror i, hlocal i⟩⟩

end FairDivision.BF.Addendum.IdenticalApproximateRows
