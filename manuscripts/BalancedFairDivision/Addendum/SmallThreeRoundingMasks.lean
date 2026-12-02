import BalancedFairDivision.Addendum.SmallThreeGridCuts
import BalancedFairDivision.Addendum.SmallThreeMeanEndpoints

/-! Rounding masks from positive overlap on lattice faces. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingMasks

open FairDivision.Topology.ConstrainedNecklace.Configuration
open HeterogeneousTwoAssembly FairDivision.Cake.NecklaceItemOverlaps FairDivision.Cake.NecklaceItemOverlaps.AffineCells
open HeterogeneousTwoSupport SmallThreeGridModel SmallThreeRoundingWeights
open SmallThreeGridCuts SmallThreeMeanEndpoints
open scoped BigOperators Classical

private theorem card_pos_real {m : ℕ} (F : GridFace m) : 0 < (F.val.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr F.property.1

private noncomputable def uniformWeights {m : ℕ} (F : GridFace m) :
    Convexity.StdSimplex ℝ ↥F.val where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => (F.val.card : ℝ)⁻¹)
  nonneg _ := inv_nonneg.mpr (card_pos_real F).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ _ : ↥F.val, (F.val.card : ℝ)⁻¹) = 1
    simp [nsmul_eq_mul, (card_pos_real F).ne']

private theorem uniform_mean {m : ℕ} (F : GridFace m) (v : GridVertex m → ℝ) :
    (∑ k : ↥F.val, (uniformWeights F).weights k * v k.val) = (∑ k ∈ F.val, v k) / F.val.card := by
  change (∑ k : ↥F.val, (F.val.card : ℝ)⁻¹ * v k.val) = _
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm (F.val.card : ℝ)⁻¹]
  rw [← Finset.attach_eq_univ, Finset.sum_attach]

private theorem mean_in_Icc {m : ℕ} (F : GridFace m) (v : GridVertex m → ℝ)
    {a b : ℝ} (within : ∀ k ∈ F.val, v k ∈ Set.Icc a b) :
    (∑ k ∈ F.val, v k) / F.val.card ∈ Set.Icc a b := by
  have lower : (∑ _ ∈ F.val, a) ≤ ∑ k ∈ F.val, v k :=
    Finset.sum_le_sum (fun k hk => (within k hk).1)
  have upper : (∑ k ∈ F.val, v k) ≤ ∑ _ ∈ F.val, b :=
    Finset.sum_le_sum (fun k hk => (within k hk).2)
  refine ⟨(le_div_iff₀ (card_pos_real F)).mpr ?_, (div_le_iff₀ (card_pos_real F)).mpr ?_⟩
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using lower
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using upper

theorem facePoint_overlap {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (s : Fin 3) (g : Fin m) :
    overlap (facePoint hm F) s g =
      (∑ k ∈ F.val, overlap (gridPoint hm k) s g) / F.val.card := by
  obtain ⟨bins, hasBin⟩ := exists_gridFace_bins hm F s
  let point (k : GridVertex m) : ScoreCellPoint 3 :=
    fun c side => endpoint m (gridPoint hm k) s c side
  have meanBin : InBins bins s (facePoint hm F) := by
    intro c side
    rw [facePoint_endpoint]
    exact mean_in_Icc F (fun k => point k c side) (fun k hk => hasBin k hk c side)
  have meanPoint (c : Slot 3) (side : Bool) : endpoint m (facePoint hm F) s c side =
      ∑ k : ↥F.val, (uniformWeights F).weights k * point k.val c side := by
    rw [facePoint_endpoint]
    exact (uniform_mean F (fun k => point k c side)).symm
  calc
    overlap (facePoint hm F) s g =
        scoreCellOverlap bins g (fun c side => endpoint m (facePoint hm F) s c side) :=
      overlap_eq_sum_binClip meanBin g
    _ = scoreCellOverlap bins g (fun c side =>
        ∑ k : ↥F.val, (uniformWeights F).weights k * point k.val c side) := by
      congr 1
      exact funext fun c => funext fun side => meanPoint c side
    _ = ∑ k : ↥F.val, (uniformWeights F).weights k * scoreCellOverlap bins g (point k.val) :=
      scoreCellOverlap_barycentric_eq bins g (uniformWeights F) (fun k => point k.val)
    _ = _ := by
      rw [← uniform_mean F (fun k => overlap (gridPoint hm k) s g)]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg ((uniformWeights F).weights k * ·) (overlap_eq_sum_binClip (hasBin k.val k.2) g).symm

theorem mem_allowedAt_iff_pos {m : ℕ} (hm : 0 < m) (F : GridFace m) (g : Fin m) (s : Fin 3) :
    s ∈ allowedAt hm F g ↔ 0 < overlap (facePoint hm F) s g := by
  rw [facePoint_overlap]
  constructor
  · intro member
    obtain ⟨k, hk, positive⟩ := (Finset.mem_filter.mp member).2
    have sumPositive := positive.trans_le (Finset.single_le_sum
      (fun other _ => overlap_nonneg (gridPoint hm other) s g) hk)
    exact div_pos sumPositive (card_pos_real F)
  · intro positive
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra! none
    have zero (k : GridVertex m) (hk : k ∈ F.val) : overlap (gridPoint hm k) s g = 0 :=
      le_antisymm (none k hk) (overlap_nonneg _ _ _)
    rw [Finset.sum_eq_zero zero, zero_div] at positive
    exact (lt_irrefl _ positive)

theorem roundingFace_geometry {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    (∃ A, RoundsFace hm F A) ∧
      (∀ A, RoundsFace hm F A → IsIntervalConnected 2 A) := by
  have onSlice := facePoint_mem_slice hm F
  constructor
  · obtain ⟨A, admissible, _⟩ := exists_items_two_endpoint_allocation (m := m)
      (by decide : 0 < (3 : ℕ)) onSlice
    have eps : 0 < roundingEpsilon 3 m := by unfold roundingEpsilon; positivity
    exact ⟨A, admissible.1, fun g => (mem_allowedAt_iff_pos hm F g (A g)).mpr
      (eps.trans_le (admissible.2.2 g))⟩
  · intro A rounds s
    obtain ⟨piece, row⟩ := exists_orderedPiece_for_overlap (m := m) onSlice.1 s
    apply selection_between_core_support (piece := piece)
    · intro g coreMember
      have full : overlap (facePoint hm F) s g = 1 := by
        rw [← row]
        exact (Finset.mem_filter.mp coreMember).2
      have holder : A g = s := by
        by_contra different
        have positive := (mem_allowedAt_iff_pos hm F g (A g)).mp (rounds.2 g)
        have upper : overlap (facePoint hm F) (A g) g + overlap (facePoint hm F) s g ≤ 1 := by
          calc
            _ = ∑ t ∈ ({A g, s} : Finset (Fin 3)), overlap (facePoint hm F) t g :=
              (Finset.sum_pair different).symm
            _ ≤ ∑ t : Fin 3, overlap (facePoint hm F) t g :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun t _ _ => overlap_nonneg _ t g)
            _ = 1 := sum_overlap_column onSlice.1 g
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, holder⟩
    · intro g member
      have holder : A g = s := (Finset.mem_filter.mp member).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [row, ← holder]
      exact (mem_allowedAt_iff_pos hm F g (A g)).mp (rounds.2 g)


end FairDivision.BF.Addendum.SmallThreeRoundingMasks
