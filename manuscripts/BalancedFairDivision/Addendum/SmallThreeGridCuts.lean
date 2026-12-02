import FairDivision.Cake.NecklaceItemOverlaps.AffineCells
import BalancedFairDivision.Addendum.SmallThreeRoundingWeights

/-! Endpoints of a grid face stay in common closed real item bins. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGridCuts

open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Cake.NecklaceItemOverlaps FairDivision.Cake.NecklaceItemOverlaps.AffineCells SmallThreeGridModel
open SmallThreeRoundingWeights
open scoped BigOperators Classical

private theorem gridCut_cast {m : ℕ} (k : GridVertex m) (stop : Prefix) :
    (gridCut k stop : ℝ) = ∑ c : Slot 3, if c.val < stop.val then
      ∑ s : Fin 3, ((k.val (s, c)).val : ℝ) else 0 := by
  unfold gridCut
  push_cast
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

private theorem gridPoint_coord {m : ℕ} (hm : 0 < m) (k : GridVertex m) (a : Vertex 3) :
    (m : ℝ) * (gridPoint hm k).val a = ((k.val a).val : ℝ) / 3 := by
  change (m : ℝ) * (((k.val a).val : ℝ) / (3 * (m : ℝ))) = _
  have h : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [h]

private theorem gridPoint_prefix {m : ℕ} (hm : 0 < m) (k : GridVertex m) (stop : Prefix) :
    slotPrefix m (gridPoint hm k) stop.val = (gridCut k stop : ℝ) / 3 := by
  rw [gridCut_cast]
  unfold slotPrefix
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun s _ => gridPoint_coord hm k (s, c))
  · simp

private def leftCut (c : Slot 3) : Prefix := ⟨c.val, by have := c.isLt; omega⟩
private def rightCut (c : Slot 3) : Prefix := ⟨c.val + 1, by have := c.isLt; omega⟩

private theorem gridCut_step {m : ℕ} (k : GridVertex m) (c : Slot 3) :
    gridCut k (rightCut c) = gridCut k (leftCut c) + ∑ s : Fin 3, (k.val (s, c)).val := by
  let atSlot (a : Vertex 3) := if a.2 = c then (k.val a).val else 0
  have contribution (a : Vertex 3) :
      (if a.2.val < (rightCut c).val then (k.val a).val else 0) =
      (if a.2.val < (leftCut c).val then (k.val a).val else 0) + atSlot a := by
    by_cases same : a.2 = c
    · have beforeRight : a.2.val < (rightCut c).val := by
        rw [same]
        exact Nat.lt_succ_self _
      have notBeforeLeft : ¬ a.2.val < (leftCut c).val := by
        rw [same]
        exact lt_irrefl _
      dsimp only [atSlot]
      rw [ite_eq_left beforeRight, ite_eq_right notBeforeLeft, ite_eq_left same, zero_add]
    · have diff : a.2.val ≠ c.val := fun equal => same (Fin.ext equal)
      have before : a.2.val < c.val + 1 ↔ a.2.val < c.val := by omega
      change (if a.2.val < c.val + 1 then (k.val a).val else 0) =
        (if a.2.val < c.val then (k.val a).val else 0) + atSlot a
      dsimp only [atSlot]
      rw [if_congr before rfl rfl, ite_eq_right same, add_zero]
  have slotSum : (∑ a : Vertex 3, atSlot a) = ∑ s : Fin 3, (k.val (s, c)).val := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    calc
      (∑ col : Slot 3, atSlot (s, col)) = atSlot (s, c) :=
        Finset.sum_eq_single c (fun col _ unequal => ite_eq_right unequal)
          (fun absent => (absent (Finset.mem_univ _)).elim)
      _ = _ := ite_eq_left rfl
  calc
    gridCut k (rightCut c) = ∑ a : Vertex 3,
        ((if a.2.val < (leftCut c).val then (k.val a).val else 0) + atSlot a) :=
      Finset.sum_congr rfl (fun a _ => contribution a)
    _ = _ := by rw [Finset.sum_add_distrib, slotSum]; rfl

private def faceEndpointCut {m : ℕ} (F : GridFace m) (s : Fin 3) (c : Slot 3) (right : Bool) :
    Prefix := if right = true ∧ (s, c) ∈ F.val.biUnion (fun k => gridSupport k.val) then
  rightCut c else leftCut c

private theorem end_gridPoint {m : ℕ} (hm : 0 < m) (F : GridFace m) (k : GridVertex m)
    (hk : k ∈ F.val) (s : Fin 3) (c : Slot 3) (right : Bool) :
    endpoint m (gridPoint hm k) s c right = (gridCut k (faceEndpointCut F s c right) : ℝ) / 3 := by
  cases right
  · have choice : faceEndpointCut F s c false = leftCut c := by
      unfold faceEndpointCut
      exact ite_eq_right (fun h => by cases h.1)
    rw [choice]
    change slotPrefix m (gridPoint hm k) (leftCut c).val +
        (if (false : Bool) = true then (m : ℝ) * (gridPoint hm k).val (s, c) else 0) = _
    rw [ite_eq_right Bool.false_ne_true, add_zero, gridPoint_prefix]
  · by_cases present : (s, c) ∈ F.val.biUnion (fun k => gridSupport k.val)
    · have choice : faceEndpointCut F s c true = rightCut c := by
        unfold faceEndpointCut
        exact ite_eq_left ⟨rfl, present⟩
      rw [choice]
      change slotPrefix m (gridPoint hm k) (leftCut c).val +
        (m : ℝ) * (gridPoint hm k).val (s, c) = _
      rw [gridPoint_prefix hm k (leftCut c)]
      have otherZero (t : Fin 3) (different : t ≠ s) : (k.val (t, c)).val = 0 := by
        by_contra nonzero
        have inK : (t, c) ∈ gridSupport k.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩
        have inF : (t, c) ∈ F.val.biUnion (fun k => gridSupport k.val) :=
          Finset.mem_biUnion.mpr ⟨k, hk, inK⟩
        exact different (congrArg Prod.fst (F.property.2.2.1.1 _ inF _ present rfl))
      have actual : (∑ t : Fin 3, (k.val (t, c)).val) = (k.val (s, c)).val :=
        Finset.sum_eq_single s (fun t _ different => otherZero t different) (by simp)
      rw [gridPoint_coord, gridCut_step, actual]
      push_cast
      ring
    · have choice : faceEndpointCut F s c true = leftCut c := by
        unfold faceEndpointCut
        exact ite_eq_right fun both => present both.2
      rw [choice]
      change slotPrefix m (gridPoint hm k) (leftCut c).val +
        (m : ℝ) * (gridPoint hm k).val (s, c) = _
      rw [gridPoint_prefix hm k (leftCut c)]
      have zero : (k.val (s, c)).val = 0 := by
        by_contra nonzero
        exact present (Finset.mem_biUnion.mpr
          ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩⟩)
      rw [gridPoint_coord, zero, Nat.cast_zero, zero_div, add_zero]

private theorem gridCut_le {m : ℕ} (k : GridVertex m) (stop : Prefix) : gridCut k stop ≤ 3 * m := by
  calc
    gridCut k stop ≤ ∑ a : Vertex 3, (k.val a).val := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs <;> simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [k.property.1]

private theorem exists_cutBin {m : ℕ} (F : GridFace m) (stop : Prefix) :
    ∃ b : Fin (m + 1), ∀ k ∈ F.val,
      (gridCut k stop : ℝ) / 3 ∈ Set.Icc (b.val : ℝ) ((b.val : ℝ) + 1) := by
  let cuts := F.val.image (fun k => gridCut k stop)
  have nonempty : cuts.Nonempty := F.property.1.image _
  let least := cuts.min' nonempty
  obtain ⟨first, inFace, hfirst⟩ := Finset.mem_image.mp (Finset.min'_mem cuts nonempty)
  change gridCut first stop = least at hfirst
  have hbound : least ≤ 3 * m := by rw [← hfirst]; exact gridCut_le first stop
  let b : Fin (m + 1) := ⟨least / 3, by omega⟩
  refine ⟨b, fun k hk => ?_⟩
  have lower : least ≤ gridCut k stop := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
  have upper : gridCut k stop ≤ least + 1 := by
    rw [← hfirst]
    exact F.property.2.2.2 k hk first inFace stop
  have bLower : 3 * b.val ≤ gridCut k stop := by
    change 3 * (least / 3) ≤ _
    omega
  have bUpper : gridCut k stop ≤ 3 * (b.val + 1) := by
    change _ ≤ 3 * (least / 3 + 1)
    omega
  have lo : 3 * (b.val : ℝ) ≤ (gridCut k stop : ℝ) := by exact_mod_cast bLower
  have hi : (gridCut k stop : ℝ) ≤ 3 * ((b.val : ℝ) + 1) := by exact_mod_cast bUpper
  exact ⟨by linarith, by linarith⟩

theorem exists_gridFace_bins {m : ℕ} (hm : 0 < m) (F : GridFace m) (s : Fin 3) :
    ∃ bins : BinAssignment 3 m, ∀ k ∈ F.val, InBins bins s (gridPoint hm k) := by
  classical
  let bins (c : Slot 3) (right : Bool) := (exists_cutBin F (faceEndpointCut F s c right)).choose
  refine ⟨bins, fun k hk c right => ?_⟩
  rw [end_gridPoint hm F k hk s c right]
  exact (exists_cutBin F (faceEndpointCut F s c right)).choose_spec k hk


end FairDivision.BF.Addendum.SmallThreeGridCuts
