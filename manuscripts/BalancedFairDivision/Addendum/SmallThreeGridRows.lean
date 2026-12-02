import BalancedFairDivision.Addendum.SmallThreeHatGeometry

/-! A three-agent source point is parametrized by at most two split rows. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGridRows

open FairDivision.Topology
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open SmallThreeGridModel SmallThreeHatGeometry
open scoped BigOperators Classical

structure RowCoordinates (x : slice 3) where
  first : Fin 3 → Slot 3
  last : Fin 3 → Slot 3
  ordered : ∀ s, first s ≤ last s
  supported : ∀ s c, (s, c) ∈ finiteSimplexSupport x.val ↔ c = first s ∨ c = last s
  hasSingleRow : ∃ s, first s = last s

private noncomputable def sliceSlots (x : slice 3) (s : Fin 3) : Finset (Slot 3) :=
  Finset.univ.filter fun c => (s, c) ∈ finiteSimplexSupport x.val

private def putLabel (s : Fin 3) : Slot 3 ↪ Vertex 3 :=
  ⟨fun c => (s, c), fun _ _ h => congrArg Prod.snd h⟩

private theorem sliceSlots_map (x : slice 3) (s : Fin 3) :
    (sliceSlots x s).map (putLabel s) = (finiteSimplexSupport x.val).filter fun a => a.1 = s := by
  ext a
  constructor
  · intro member
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, rfl⟩
  · rcases a with ⟨t, c⟩
    intro member
    obtain ⟨hc, rfl⟩ := Finset.mem_filter.mp member
    exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

noncomputable def sourceRows (x : slice 3) : RowCoordinates x := by
  have nonempty (s : Fin 3) : (sliceSlots x s).Nonempty := by
    obtain ⟨c, hc⟩ := exists_slot_pos_of_mem_slice (by decide : 0 < (3 : ℕ)) x.property s
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_finiteSimplexSupport_iff _ _).mpr hc⟩⟩
  have allowed : Allowed (finiteSimplexSupport x.val) := x.property.1
  have capacities := (allowed_iff_symmetrized (by decide : 0 < (3 : ℕ)) _).mp allowed
  have cardMap (s : Fin 3) :
      (sliceSlots x s).card = ((finiteSimplexSupport x.val).filter fun a => a.1 = s).card := by
    rw [← sliceSlots_map, Finset.card_map]
  let lo (s : Fin 3) := (sliceSlots x s).min' (nonempty s)
  let hi (s : Fin 3) := (sliceSlots x s).max' (nonempty s)
  have loMem (s : Fin 3) : lo s ∈ sliceSlots x s := Finset.min'_mem _ _
  have hiMem (s : Fin 3) : hi s ∈ sliceSlots x s := Finset.max'_mem _ _
  have loHi (s : Fin 3) : lo s ≤ hi s := Finset.min'_le _ _ (hiMem s)
  have pairSubset (s : Fin 3) : {lo s, hi s} ⊆ sliceSlots x s := by
    intro c member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact loMem s
    · rw [Finset.mem_singleton.mp member]
      exact hiMem s
  have pairEq (s : Fin 3) : sliceSlots x s = {lo s, hi s} := by
    by_cases same : lo s = hi s
    · refine Finset.Subset.antisymm ?_ (pairSubset s)
      intro c hc
      have least : lo s ≤ c := Finset.min'_le _ _ hc
      have most : c ≤ hi s := Finset.le_max' _ _ hc
      rw [← same] at most
      exact Finset.mem_insert.mpr (Or.inl (le_antisymm most least))
    · apply (Finset.eq_of_subset_of_card_le (pairSubset s) ?_).symm
      have bound : (sliceSlots x s).card ≤ 2 := (cardMap s).trans_le (capacities.2.1 s)
      simpa [same] using bound
  refine ⟨lo, hi, loHi, ?_, ?_⟩
  · intro s c
    have membership : (s, c) ∈ finiteSimplexSupport x.val ↔ c ∈ sliceSlots x s := by
      simp [sliceSlots]
    simpa only [pairEq, Finset.mem_insert, Finset.mem_singleton] using membership
  · obtain ⟨s, hs⟩ := capacities.2.2
    refine ⟨s, ?_⟩
    by_contra different
    have lower : 2 ≤ (sliceSlots x s).card := by rw [pairEq]; simp [different]
    have upper : (sliceSlots x s).card ≤ 1 := (cardMap s).trans_le hs
    omega

def scaled (m : ℕ) (x : slice 3) (a : Vertex 3) : ℝ := 3 * (m : ℝ) * x.val.val a

theorem scaled_row_total (m : ℕ) (x : slice 3) (s : Fin 3) :
    (∑ c : Slot 3, scaled m x (s, c)) = m := by
  have row : (∑ c : Slot 3, x.val.val (s, c)) = (3 : ℝ)⁻¹ := x.property.2 s
  unfold scaled
  rw [← Finset.mul_sum, row]
  ring

theorem scaled_zero_outside {m : ℕ} {x : slice 3} (R : RowCoordinates x) {s c}
    (lo : c ≠ R.first s) (hi : c ≠ R.last s) : scaled m x (s, c) = 0 := by
  have absent : (s, c) ∉ finiteSimplexSupport x.val := fun present =>
    ((R.supported s c).mp present).elim lo hi
  have weightZero : x.val.val (s, c) = 0 := le_antisymm
    (le_of_not_gt fun positive => absent ((mem_finiteSimplexSupport_iff _ _).mpr positive))
    (x.val.property.1 (s, c))
  simp [scaled, weightZero]

theorem grid_zero_outside {m : ℕ} {x : slice 3} (R : RowCoordinates x) {k : GridVertex m}
    (positive : 0 < hat x k) {s c} (lo : c ≠ R.first s) (hi : c ≠ R.last s) :
    (k.val (s, c)).val = 0 := by
  by_contra nonzero
  have present : (s, c) ∈ gridSupport k.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩
  exact ((R.supported s c).mp (hat_positive_support_subset positive present)).elim lo hi


end FairDivision.BF.Addendum.SmallThreeGridRows
