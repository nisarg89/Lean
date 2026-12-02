import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces.Model
import FairDivision.Topology.FiniteOrderComplex.Realization

/-! Relabeling, dimension, and stabilizers of full-label source face chains. -/

set_option autoImplicit false

namespace FairDivision.Topology.ConstrainedNecklace.FullLabelFaces

open FairDivision.Topology
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.FiniteOrderComplex

theorem fullLabels_support_of_mem_slice {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) :
    FullLabels (finiteSimplexSupport x.val) := by
  intro label
  obtain ⟨slot, hslot⟩ := exists_slot_pos_of_mem_slice hn x.property label
  exact ⟨slot, (mem_finiteSimplexSupport_iff x.val _).mpr hslot⟩

/-- The positive support face, which contains a slot of every label. -/
noncomputable def supportFace {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) : AllowedFace n :=
  ⟨finiteSimplexSupport x.val, x.property.1, fullLabels_support_of_mem_slice hn x⟩

private theorem isAllowedFace_map {n : ℕ} (perm : Equiv.Perm (Fin n))
    {F : Finset (Vertex n)} (h : Allowed F ∧ FullLabels F) :
    Allowed (F.map (vertexPerm perm).toEmbedding) ∧
      FullLabels (F.map (vertexPerm perm).toEmbedding) := by
  refine ⟨h.1.relabel perm, ?_⟩
  intro label
  obtain ⟨old, rfl⟩ := perm.surjective label
  obtain ⟨slot, hslot⟩ := h.2 old
  exact ⟨slot, Finset.mem_map.mpr ⟨(old, slot), hslot, rfl⟩⟩

/-- Relabel a face while keeping all slot indices fixed. -/
def relabelFace {n : ℕ} (perm : Equiv.Perm (Fin n)) : Equiv.Perm (AllowedFace n) :=
  (Equiv.finsetCongr (vertexPerm perm)).subtypeEquiv fun F => by
    refine ⟨isAllowedFace_map perm, ?_⟩
    intro h
    have undo := isAllowedFace_map perm.symm h
    change Allowed ((Equiv.finsetCongr (vertexPerm perm)).symm
        (Equiv.finsetCongr (vertexPerm perm) F)) ∧
      FullLabels ((Equiv.finsetCongr (vertexPerm perm)).symm
        (Equiv.finsetCongr (vertexPerm perm) F)) at undo
    simpa only [Equiv.symm_apply_apply] using undo

@[simp] theorem relabelFace_val {n : ℕ} (perm : Equiv.Perm (Fin n)) (F : AllowedFace n) :
    (relabelFace perm F).val = F.val.map (vertexPerm perm).toEmbedding := rfl

theorem relabelFace_le_iff {n : ℕ} (perm : Equiv.Perm (Fin n)) (F G : AllowedFace n) :
    relabelFace perm F ≤ relabelFace perm G ↔ F ≤ G :=
  Finset.map_subset_map

@[simp] theorem relabelFace_refl {n : ℕ} (F : AllowedFace n) :
    relabelFace (Equiv.refl (Fin n)) F = F := by
  apply Subtype.ext
  have hrefl : vertexPerm (Equiv.refl (Fin n)) = Equiv.refl (Vertex n) := by
    apply Equiv.ext
    intro v
    rfl
  simp [hrefl]

theorem relabelFace_trans {n : ℕ} (first second : Equiv.Perm (Fin n)) (F : AllowedFace n) :
    relabelFace second (relabelFace first F) = relabelFace (first.trans second) F := by
  apply Subtype.ext
  simp only [relabelFace_val, Finset.map_map]
  rfl

theorem face_card_bounds {n : ℕ} (F : AllowedFace n) :
    n ≤ F.val.card ∧ F.val.card ≤ 2 * n - 1 := by
  have allLabels : F.val.image Prod.fst = (Finset.univ : Finset (Fin n)) := by
    apply Finset.eq_univ_of_forall
    intro label
    obtain ⟨slot, hslot⟩ := F.property.2 label
    exact Finset.mem_image.mpr ⟨(label, slot), hslot, rfl⟩
  have hcard := Finset.card_image_le (s := F.val) (f := (Prod.fst : Vertex n → Fin n))
  exact ⟨by simpa only [allLabels, Finset.card_univ, Fintype.card_fin] using hcard,
    F.property.1.2.2⟩

private theorem eq_of_card_of_mem_chain {n : ℕ} (C : OrderFace (AllowedFace n))
    {F G : AllowedFace n} (hF : F ∈ C.val) (hG : G ∈ C.val) (hcard : F.val.card = G.val.card) :
    F = G := by
  rcases ((mem_orderComplex_iff C.val).mp C.property).2 F hF G hG with h | h
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.ge)
  · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h hcard.le)).symm

theorem chain_card_le {n : ℕ} (hn : 0 < n) (C : OrderFace (AllowedFace n)) :
    C.val.card ≤ n := by
  let rank (F : AllowedFace n) : Fin n :=
    ⟨F.val.card - n, by have := (face_card_bounds F).2; omega⟩
  have upper : C.val.card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn rank (fun _ _ => Finset.mem_univ _) ?_
    intro F hF G hG eq
    have hr : F.val.card - n = G.val.card - n := congrArg Fin.val eq
    have hFn := (face_card_bounds F).1
    have hGn := (face_card_bounds G).1
    exact eq_of_card_of_mem_chain C hF hG (by omega)
  simpa using upper

theorem relabel_fixed_face {n : ℕ} (perm : Equiv.Perm (Fin n)) (F : AllowedFace n)
    (fixes : F.val.map (vertexPerm perm).toEmbedding = F.val) :
    perm = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro label
  obtain ⟨slot, hslot⟩ := F.property.2 label
  have hnew : (perm label, slot) ∈ F.val := by
    rw [← fixes]
    exact Finset.mem_map.mpr ⟨(label, slot), hslot, rfl⟩
  exact congrArg Prod.fst (F.property.1.1 _ hnew _ hslot rfl)

theorem relabel_fixed_chain {n : ℕ} (perm : Equiv.Perm (Fin n))
    (C : OrderFace (AllowedFace n)) (fixes : C.val.map (relabelFace perm).toEmbedding = C.val) :
    perm = Equiv.refl (Fin n) := by
  obtain ⟨F, hF⟩ := ((mem_orderComplex_iff C.val).mp C.property).1
  have hmap : relabelFace perm F ∈ C.val := by
    rw [← fixes]
    exact Finset.mem_map.mpr ⟨F, hF, rfl⟩
  have eq := eq_of_card_of_mem_chain C hmap hF (by simp)
  apply relabel_fixed_face perm F
  simpa using congrArg Subtype.val eq

end FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
