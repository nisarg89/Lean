import BalancedFairDivision.Addendum.ItemsThreeSlotTarget
import FairDivision.Topology.Volovikov.UniversalJoinRealization

/-! Relabel positions without changing the physical slots of a rounding. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.ItemsThreeSlotAction

open ItemsThreeSlotTarget FairDivision.Topology.FiniteOrderComplex FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped BigOperators

def relabelAmbient {n m : ℕ} (perm : Equiv.Perm (Fin n)) :
    RoundingAmbient n m ≃o RoundingAmbient n m := by
  let parts := (vertexPerm perm).arrowCongr (Equiv.refl (Finset (Fin m)))
  let credits := perm.arrowCongr (Equiv.refl (Fin 2))
  let e := parts.prodCongr credits
  refine e.toOrderIso ?_ ?_
  · intro x y h
    exact ⟨fun a => h.1 ((vertexPerm perm).symm a), fun s => h.2 (perm.symm s)⟩
  · intro x y h
    exact ⟨fun a => h.1 (vertexPerm perm a), fun s => h.2 (perm s)⟩

@[simp] theorem relabelAmbient_parts {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (x : RoundingAmbient n m) (s : Fin n) (c : Slot n) :
    (relabelAmbient perm x).1 (perm s, c) = x.1 (s, c) := by
  change x.1 ((vertexPerm perm).symm (vertexPerm perm (s,c))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem relabelAmbient_credit {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (x : RoundingAmbient n m) (s : Fin n) :
    (relabelAmbient perm x).2 (perm s) = x.2 s := by
  change x.2 (perm.symm (perm s)) = x.2 s
  rw [Equiv.symm_apply_apply]

private theorem packing_forward {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (F : Finset (Vertex n)) (x : RoundingAmbient n m) (valid : facePacking F x) :
    facePacking (F.map (vertexPerm perm).toEmbedding) (relabelAmbient perm x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨⟨s, c⟩, rfl⟩ := (vertexPerm perm).surjective a
    change HasAtMostIntervals 1 ((relabelAmbient perm x).1 (perm s, c))
    simpa only [relabelAmbient_parts] using valid.1 (s, c)
  · intro a outside
    obtain ⟨⟨s, c⟩, rfl⟩ := (vertexPerm perm).surjective a
    change (relabelAmbient perm x).1 (perm s, c) = ∅
    rw [relabelAmbient_parts]
    exact valid.2.1 (s, c) (fun h => outside (Finset.mem_map.mpr ⟨(s, c), h, rfl⟩))
  · intro a b ordered i hi j hj
    obtain ⟨⟨s, c⟩, rfl⟩ := (vertexPerm perm).surjective a
    obtain ⟨⟨t, d⟩, rfl⟩ := (vertexPerm perm).surjective b
    change i ∈ (relabelAmbient perm x).1 (perm s, c) at hi
    change j ∈ (relabelAmbient perm x).1 (perm t, d) at hj
    rw [relabelAmbient_parts] at hi hj
    exact valid.2.2.1 (s, c) (t, d) ordered i hi j hj
  · intro s
    obtain ⟨old, rfl⟩ := perm.surjective s
    simpa only [relabelAmbient_parts, relabelAmbient_credit] using valid.2.2.2.1 old
  · change (∑ s, (x.2 (perm.symm s) : ℕ)) ≤ _
    exact (Equiv.sum_comp perm.symm (fun s => (x.2 s : ℕ))).trans_le valid.2.2.2.2

theorem facePacking_relabel_iff {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (F : Finset (Vertex n)) (x : RoundingAmbient n m) :
    facePacking (F.map (vertexPerm perm).toEmbedding) (relabelAmbient perm x) ↔
    facePacking F x := by
  refine ⟨?_, packing_forward perm F x⟩
  intro valid
  have restored := packing_forward perm.symm _ _ valid
  have faceBack : (F.map (vertexPerm perm).toEmbedding).map (vertexPerm perm.symm).toEmbedding =
      F := (Equiv.finsetCongr (vertexPerm perm)).symm_apply_apply F
  have rawBack : relabelAmbient perm.symm (relabelAmbient perm x) = x :=
    (relabelAmbient perm).symm_apply_apply x
  simpa only [faceBack, rawBack] using restored

private theorem valid_slot_relabel {n m : ℕ} (perm : Equiv.Perm (Fin n))
    {x : RoundingAmbient n m} (valid : ∃ F, Allowed F ∧ facePacking F x) :
    ∃ F, Allowed F ∧ facePacking F (relabelAmbient perm x) := by
  obtain ⟨F, allowed, packing⟩ := valid
  exact ⟨_, allowed.relabel perm, packing_forward perm F x packing⟩

def relabelSlotTarget {n m : ℕ} (perm : Equiv.Perm (Fin n)) :
    SlotTarget n m ≃o SlotTarget n m := by
  let raw : RoundingAmbient n m ≃o RoundingAmbient n m := relabelAmbient perm
  let e : SlotTarget n m ≃ SlotTarget n m := raw.toEquiv.subtypeEquiv fun x => by
    refine ⟨valid_slot_relabel perm, ?_⟩
    intro forward
    have restored := valid_slot_relabel perm.symm forward
    have rawBack : relabelAmbient perm.symm (raw.toEquiv x) = x := raw.symm_apply_apply x
    simpa only [rawBack] using restored
  exact e.toOrderIso (fun _ _ h => raw.monotone h) (fun _ _ h => raw.symm.monotone h)

@[simp] theorem relabelSlotTarget_val {n m : ℕ} (perm : Equiv.Perm (Fin n)) (x : SlotTarget n m) :
    (relabelSlotTarget perm x).val = relabelAmbient perm x := rfl

private theorem image_chain {V W : Type*} [Preorder V] [Preorder W] [DecidableEq W]
    (f : V →o W) {S : Finset V} (chain : S ∈ orderComplex V) :
    S.image f ∈ orderComplex W := by
  refine ⟨chain.1.image _, ?_⟩
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact (chain.2 x hx y hy).imp (fun h => f.monotone h) (fun h => f.monotone h)

/-- Order equivalences push support chains forward and backward. -/
noncomputable def poolPointOrderIso {V W : Type*} [Fintype V] [Fintype W]
    [Preorder V] [Preorder W] (e : V ≃o W) : OrderPoint V ≃ₜ OrderPoint W := by
  classical
  exact realizationHomeomorphOfVertexEquiv (orderComplex V) (orderComplex W) e.toEquiv
    (fun _ chain => image_chain e.toOrderEmbedding.toOrderHom chain)
    (fun _ chain => image_chain e.symm.toOrderEmbedding.toOrderHom chain)

noncomputable def relabelSlotPoint {n m : ℕ} (perm : Equiv.Perm (Fin n)) :
    OrderPoint (SlotTarget n m) ≃ₜ OrderPoint (SlotTarget n m) :=
  poolPointOrderIso (relabelSlotTarget perm)

@[simp] theorem relabelSlotPoint_val {n m : ℕ} (perm : Equiv.Perm (Fin n))
    (x : OrderPoint (SlotTarget n m)) :
    (relabelSlotPoint perm x).val = stdSimplex.map (relabelSlotTarget perm).toEquiv x.val := rfl

theorem relabelSlotPoint_refl {n m : ℕ} (x : OrderPoint (SlotTarget n m)) :
    relabelSlotPoint (Equiv.refl (Fin n)) x = x := by
  apply Subtype.ext
  rw [relabelSlotPoint_val]
  have idMap : ((relabelSlotTarget (Equiv.refl (Fin n))).toEquiv : SlotTarget n m → _) = id := by
    funext y
    exact Subtype.ext rfl
  rw [idMap, stdSimplex.map_id_apply]

theorem relabelSlotPoint_trans {n m : ℕ} (first second : Equiv.Perm (Fin n))
    (x : OrderPoint (SlotTarget n m)) :
    relabelSlotPoint second (relabelSlotPoint first x) =
    relabelSlotPoint (first.trans second) x := by
  apply Subtype.ext
  simp only [relabelSlotPoint_val, stdSimplex.map_comp_apply]
  congr 1

theorem slotCarrier_relabel_iff {n m : ℕ} (perm : Equiv.Perm (Fin n)) (F : AllowedFace n)
    (x : OrderPoint (SlotTarget n m)) :
    relabelSlotPoint perm x ∈ slotCarrier (relabelFace perm F) ↔ x ∈ slotCarrier F := by
  classical
  change (∀ v ∈ finiteSimplexSupport (relabelSlotPoint perm x).val,
    facePacking (relabelFace perm F).val v.val) ↔
    ∀ v ∈ finiteSimplexSupport x.val, facePacking F.val v.val
  rw [relabelSlotPoint_val, Volovikov.finiteSimplexSupport_map_equiv]
  constructor
  · intro after v hv
    have lifted := after _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    exact (facePacking_relabel_iff perm F.val v.val).mp lifted
  · intro before v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (facePacking_relabel_iff perm F.val u.val).mpr (before u hu)


end FairDivision.BF.Addendum.ItemsThreeSlotAction
