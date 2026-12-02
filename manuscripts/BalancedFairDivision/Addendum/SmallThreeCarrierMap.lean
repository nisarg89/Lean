import BalancedFairDivision.Addendum.ItemsThreeCarrierFilling
import BalancedFairDivision.Addendum.SmallThreeCutIncidence
import BalancedFairDivision.Addendum.SmallThreeFlagAction
import BalancedFairDivision.Addendum.SmallThreeGridHats
import BalancedFairDivision.Addendum.SmallThreeMaskStability
import BalancedFairDivision.Addendum.SmallThreeRoundingAction

/-! Nested equivariant carriers map the three-agent grid into the allocation flag. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeCarrierMap

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.BalancedFairDivision.Addendum.CakeFavoriteSource
open ItemsThreeCarrierFilling SmallAgentFlag SmallThreeCutIncidence SmallThreeFlagAction
open SmallThreeGridModel SmallThreeGridHats SmallThreeMaskStability SmallThreeRoundingWeights
open SmallThreeRoundingAction

theorem fourPartial_mask_stable {m : ℕ} (hm : 0 < m) {F G : GridFace m}
    (subset : F.val ⊆ G.val) (hfour : (partialItems hm F).card = 4) :
    allowedAt hm F = allowedAt hm G := by
  have bounds := roundingFace_cutBounds hm G
  exact fourPartial_of_cutBounds hm subset hfour (roundingFace_cutBounds hm F).1
    bounds.2.1 bounds.2.2

theorem roundingCarrier_mono {m : ℕ} (hm : 0 < m) {F G : GridFace m}
    (subset : F.val ⊆ G.val) : roundingCarrier hm F ⊆ roundingCarrier hm G :=
  roundingCarrier_mono_of_stable hm subset (fun exceptional => fourPartial_mask_stable hm subset exceptional.1)

theorem roundingCarrier_relabel_iff {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3))
    (F : GridFace m) (x : FlagPoint 3 m) :
    flagRelabel p x ∈ roundingCarrier hm (relabelGridFace hm p F) ↔ x ∈ roundingCarrier hm F := by
  simp only [roundingCarrier, Set.mem_setOf_eq, flagRelabel_support]
  constructor
  · rintro (base | ⟨exceptional, A', hA', candidate, rest⟩)
    · left
      intro A hA
      exact (roundsFace_relabel_iff hm p F A).mp
        (base _ (Finset.mem_map_of_mem _ hA))
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hA'
      refine Or.inr ⟨(exceptionalMask_relabel_iff hm p F).mp exceptional, A, hA,
        (coneCandidate_relabel_iff hm p F A).mp candidate, ?_⟩
      intro B hB
      rcases rest (relabelAllocation p B) (Finset.mem_map_of_mem _ hB) with same | rounding
      · exact Or.inl ((relabelAllocation p).injective same)
      · exact Or.inr ((roundsFace_relabel_iff hm p F B).mp rounding)
  · rintro (base | ⟨exceptional, A, hA, candidate, rest⟩)
    · left
      intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
      exact (roundsFace_relabel_iff hm p F B).mpr (base B hB)
    · refine Or.inr ⟨(exceptionalMask_relabel_iff hm p F).mpr exceptional,
        relabelAllocation p A, Finset.mem_map_of_mem _ hA,
        (coneCandidate_relabel_iff hm p F A).mpr candidate, ?_⟩
      intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hB'
      rcases rest B hB with rfl | rounding
      · exact Or.inl rfl
      · exact Or.inr ((roundsFace_relabel_iff hm p F B).mpr rounding)

open Classical in
private noncomputable def cellCarrier {m : ℕ} (hm : 0 < m)
    (F : Finset (GridVertex m)) : Set (FlagPoint 3 m) :=
  if valid : IsGridFace F then roundingCarrier hm ⟨F, valid⟩ else ∅

private theorem cellCarrier_at {m : ℕ} (hm : 0 < m)
    (F : Finset (GridVertex m)) (valid : IsGridFace F) :
    cellCarrier hm F = roundingCarrier hm ⟨F, valid⟩ := by
  unfold cellCarrier
  rw [dif_pos valid]

private noncomputable def gridEquivariantCarrier {m : ℕ} (hm : 0 < m) :
    EquivariantCarrier (Equiv.Perm (Fin 3)) (GridVertex m) (FlagPoint 3 m) where
  source :=
    { toFun := gridRelabel
      map_one' := (gridRelabel_action m).1
      map_mul' := (gridRelabel_action m).2 }
  target := flagAction 3 m
  complex := gridComplex m
  carrier := cellCarrier hm
  invariant p F hF := (gridFace_action hm p ⟨F, hF⟩).1
  free p F hF fixed := (gridFace_action hm p ⟨F, hF⟩).2 fixed
  nested F G hF hG subset := by
    rw [cellCarrier_at hm F hF, cellCarrier_at hm G hG]
    exact roundingCarrier_mono hm subset
  equivariant p F hF y hy := by
    change flagRelabel p y ∈ cellCarrier hm (F.map (gridRelabel p).toEmbedding)
    rw [cellCarrier_at hm F hF] at hy
    rw [cellCarrier_at hm _ (gridFace_action hm p ⟨F, hF⟩).1]
    exact (roundingCarrier_relabel_iff hm p ⟨F, hF⟩ y).mpr hy

theorem exists_equivariant_allocation_map_of_connected {m : ℕ} (hm : 0 < m)
    (connected : ∀ F : GridFace m, NullConnectedSpace 1 ↥(roundingCarrier hm F)) :
    ∃ f : C(↥(slice 3), FlagPoint 3 m),
      ∀ (p : Equiv.Perm (Fin 3)) (x : slice 3),
        (f ⟨relabel p x.val, relabel_mem_slice p x.property⟩).val =
          relabelWeights p (f x).val := by
  let E := gridEquivariantCarrier hm
  have dim (F : Finset (GridVertex m)) (valid : F ∈ E.complex) : F.card ≤ 1 + 2 :=
    valid.2.1
  have localConn (F : Finset (GridVertex m)) (valid : F ∈ E.complex) :
      NullConnectedSpace 1 ↥(E.carrier F) := by
    change NullConnectedSpace 1 ↥(cellCarrier hm F)
    rw [cellCarrier_at hm F valid]
    exact connected ⟨F, valid⟩
  obtain ⟨fill, hfill⟩ := exists_carried_equivariant_map E 1 dim localConn
  obtain ⟨grid, hgrid⟩ := exists_slice_to_grid hm
  refine ⟨fill.comp grid, ?_⟩
  intro p x
  let x' : slice 3 := ⟨relabel p x.val, relabel_mem_slice p x.property⟩
  have inputAction : (grid x').val = simplexAction E.source p (grid x).val := by
    apply Subtype.ext
    funext k
    obtain ⟨j, rfl⟩ := (gridRelabel p).surjective k
    exact (hgrid p x j).trans
      (simplexIndexHomeomorph_weight (gridRelabel p) (grid x).val j).symm
  change (fill (grid x')).val = relabelWeights p (fill (grid x)).val
  exact (congrArg Subtype.val (hfill.2 p (grid x) (grid x') inputAction)).trans
    (flagRelabel_val p (fill (grid x)))


end FairDivision.BF.Addendum.SmallThreeCarrierMap
