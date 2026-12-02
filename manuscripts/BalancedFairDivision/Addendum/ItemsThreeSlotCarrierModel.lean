import FairDivision.Topology.EquivariantCarrier.Model
import BalancedFairDivision.Addendum.ItemsThreeSlotAction
import FairDivision.Topology.NerveConnectivity.BarycentricSubdivision

/-! Use the greatest source face of each chain to define its rounding carrier. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeCarrierFilling

open FairDivision.Topology.EquivariantCarrier
open FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.ConstrainedNecklace.FullLabelFaces FairDivision.Topology.FiniteOrderComplex ItemsThreeSlotAction ItemsThreeSlotTarget

def allowedFaceAction (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (AllowedFace n) where
  toFun := relabelFace
  map_one' := by
    apply Equiv.ext
    exact relabelFace_refl
  map_mul' p q := by
    apply Equiv.ext
    intro F
    exact (relabelFace_trans q p F).symm

noncomputable def slotPointAction (n m : ℕ) :
    Equiv.Perm (Fin n) →* (OrderPoint (SlotTarget n m) ≃ₜ OrderPoint (SlotTarget n m)) where
  toFun := relabelSlotPoint
  map_one' := by
    apply Homeomorph.ext
    exact relabelSlotPoint_refl
  map_mul' p q := by
    apply Homeomorph.ext
    intro x
    exact (relabelSlotPoint_trans q p x).symm

theorem exists_greatest_source_face {n : ℕ} (C : OrderFace (AllowedFace n)) :
    ∃ F ∈ C.val, ∀ G ∈ C.val, G ≤ F := by
  let raw := C.val.image (fun F : AllowedFace n => F.val)
  have hC := (mem_orderComplex_iff C.val).mp C.property
  have chain : IsChain (· ⊆ ·) (raw : Set (Finset (Vertex n))) := by
    intro F hF G hG _
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hG
    exact hC.2 f hf g hg
  obtain ⟨top, htop, maximal⟩ := finiteChain_exists_greatest raw (hC.1.image _) chain
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp htop
  exact ⟨F, hF, fun G hG => maximal G.val (Finset.mem_image_of_mem _ hG)⟩

noncomputable def greatestSourceFace {n : ℕ} (C : OrderFace (AllowedFace n)) : AllowedFace n :=
  (exists_greatest_source_face C).choose

theorem greatestSourceFace_mem {n : ℕ} (C : OrderFace (AllowedFace n)) :
    greatestSourceFace C ∈ C.val := (exists_greatest_source_face C).choose_spec.1

theorem le_greatestSourceFace {n : ℕ} (C : OrderFace (AllowedFace n)) (G : AllowedFace n)
    (hG : G ∈ C.val) : G ≤ greatestSourceFace C :=
  (exists_greatest_source_face C).choose_spec.2 G hG

theorem mapped_source_chain {n : ℕ} (p : Equiv.Perm (Fin n)) (C : OrderFace (AllowedFace n)) :
    faceImage (allowedFaceAction n) p C.val ∈ orderComplex (AllowedFace n) := by
  have hC := (mem_orderComplex_iff C.val).mp C.property
  refine (mem_orderComplex_iff _).mpr ⟨Finset.map_nonempty.mpr hC.1, ?_⟩
  intro F hF G hG
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hF
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hG
  exact (hC.2 f hf g hg).imp ((relabelFace_le_iff p f g).mpr) ((relabelFace_le_iff p g f).mpr)

theorem greatestSourceFace_relabel {n : ℕ} (p : Equiv.Perm (Fin n)) (C : OrderFace (AllowedFace n)) :
    greatestSourceFace ⟨faceImage (allowedFaceAction n) p C.val, mapped_source_chain p C⟩ =
      relabelFace p (greatestSourceFace C) := by
  let D : OrderFace (AllowedFace n) := ⟨_, mapped_source_chain p C⟩
  change greatestSourceFace D = _
  apply le_antisymm
  · obtain ⟨F, hF, eq⟩ := Finset.mem_map.mp (greatestSourceFace_mem D)
    rw [← eq]
    exact (relabelFace_le_iff p F _).mpr (le_greatestSourceFace C F hF)
  · apply le_greatestSourceFace D
    exact Finset.mem_map.mpr ⟨greatestSourceFace C, greatestSourceFace_mem C, rfl⟩

private noncomputable def slotChainCarrier (n m : ℕ) (C : Finset (AllowedFace n)) :
    Set (OrderPoint (SlotTarget n m)) := by
  classical
  exact if hC : C ∈ orderComplex (AllowedFace n) then
    slotCarrier (greatestSourceFace ⟨C, hC⟩) else ∅

private theorem slotChainCarrier_eq {n m : ℕ} (C : OrderFace (AllowedFace n)) :
    slotChainCarrier n m C.val = slotCarrier (greatestSourceFace C) := by
  exact dite_eq_left C.property

/-- The nested carrier on the common finite-pool target. -/
noncomputable def slotEquivariantCarrier (n m : ℕ) :
    EquivariantCarrier (Equiv.Perm (Fin n)) (AllowedFace n) (OrderPoint (SlotTarget n m)) where
  source := allowedFaceAction n
  target := slotPointAction n m
  complex := orderComplex (AllowedFace n)
  carrier := slotChainCarrier n m
  invariant p C hC := mapped_source_chain p ⟨C, hC⟩
  nested C D hC hD contained := by
    rw [slotChainCarrier_eq (m := m) ⟨C, hC⟩, slotChainCarrier_eq (m := m) ⟨D, hD⟩]
    exact slotCarrier_mono (le_greatestSourceFace ⟨D, hD⟩ _
      (contained (greatestSourceFace_mem ⟨C, hC⟩)))
  equivariant p C hC y hy := by
    rw [slotChainCarrier_eq (m := m) ⟨C, hC⟩] at hy
    rw [slotChainCarrier_eq (m := m) ⟨_, mapped_source_chain p ⟨C, hC⟩⟩,
      greatestSourceFace_relabel]
    exact (slotCarrier_relabel_iff p (greatestSourceFace ⟨C, hC⟩) y).mpr hy
  free p C hC same := relabel_fixed_chain p ⟨C, hC⟩ same

theorem slotEquivariantCarrier_value {n m : ℕ} (C : OrderFace (AllowedFace n)) :
    (slotEquivariantCarrier n m).carrier C.val = slotCarrier (greatestSourceFace C) :=
  slotChainCarrier_eq C

end FairDivision.BF.Addendum.ItemsThreeCarrierFilling
