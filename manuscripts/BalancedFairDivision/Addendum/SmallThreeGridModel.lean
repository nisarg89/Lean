import FairDivision.Topology.ConstrainedNecklace.Configuration
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-! The finite integer-third grid for the three-agent equal-length slice. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeGridModel

open FairDivision.Topology.ConstrainedNecklace.Configuration
open scoped BigOperators Classical

def gridSupport {m : ℕ} (k : Vertex 3 → Fin (m + 1)) : Finset (Vertex 3) :=
  Finset.univ.filter fun a => (k a).val ≠ 0

abbrev GridVertex (m : ℕ) := {k : Vertex 3 → Fin (m + 1) //
  (∀ s : Fin 3, (∑ c : Slot 3, (k (s, c)).val) = m) ∧ Allowed (gridSupport k)}

noncomputable instance (m : ℕ) : Fintype (GridVertex m) := Fintype.ofFinite _

abbrev Prefix := Fin (3 * 3 - 1)

def gridCut {m : ℕ} (k : GridVertex m) (stop : Prefix) : ℕ :=
  ∑ a : Vertex 3, if a.2.val < stop.val then (k.val a).val else 0

def IsGridFace {m : ℕ} (F : Finset (GridVertex m)) : Prop :=
  F.Nonempty ∧ F.card ≤ 3 ∧ Allowed (F.biUnion fun k => gridSupport k.val) ∧
    ∀ k ∈ F, ∀ l ∈ F, ∀ stop, gridCut k stop ≤ gridCut l stop + 1

abbrev GridFace (m : ℕ) := {F : Finset (GridVertex m) // IsGridFace F}

theorem gridFace_downward {m : ℕ} {F G : Finset (GridVertex m)}
    (hF : IsGridFace F) (hG : G.Nonempty) (hGF : G ⊆ F) : IsGridFace G := by
  refine ⟨hG, (Finset.card_le_card hGF).trans hF.2.1, hF.2.2.1.mono ?_, ?_⟩
  · intro a ha
    obtain ⟨k, hk, ha⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_biUnion.mpr ⟨k, hGF hk, ha⟩
  · intro k hk l hl stop
    exact hF.2.2.2 k (hGF hk) l (hGF hl) stop

noncomputable def gridComplex (m : ℕ) : PreAbstractSimplicialComplex (GridVertex m) where
  faces := {F | IsGridFace F}
  isRelLowerSet_faces := by
    intro F hF
    exact ⟨hF.1, fun G hGF hG => gridFace_downward hF hG hGF⟩

private def relabelData {m : ℕ} (p : Equiv.Perm (Fin 3))
    (k : Vertex 3 → Fin (m + 1)) : Vertex 3 → Fin (m + 1) :=
  fun a => k ((vertexPerm p).symm a)

private theorem gridSupport_relabelData {m : ℕ} (p : Equiv.Perm (Fin 3))
    (k : Vertex 3 → Fin (m + 1)) :
    gridSupport (relabelData p k) = (gridSupport k).map (vertexPerm p).toEmbedding := by
  ext a
  obtain ⟨b, rfl⟩ := (vertexPerm p).surjective a
  simp [gridSupport, relabelData]

private def permuteGrid {m : ℕ} (p : Equiv.Perm (Fin 3)) (k : GridVertex m) : GridVertex m :=
  ⟨relabelData p k.val,
    fun s => k.property.1 (p.symm s),
    by rw [gridSupport_relabelData]; exact k.property.2.relabel p⟩

noncomputable def gridRelabel {m : ℕ} (p : Equiv.Perm (Fin 3)) : Equiv.Perm (GridVertex m) where
  toFun := permuteGrid p
  invFun := permuteGrid p.symm
  left_inv k := by
    apply Subtype.ext
    funext a
    rcases a with ⟨s, c⟩
    change k.val (p.symm (p s), c) = k.val (s, c)
    rw [Equiv.symm_apply_apply]
  right_inv k := by
    apply Subtype.ext
    funext a
    rcases a with ⟨s, c⟩
    change k.val (p (p.symm s), c) = k.val (s, c)
    rw [Equiv.apply_symm_apply]

theorem gridRelabel_apply {m : ℕ} (p : Equiv.Perm (Fin 3)) (k : GridVertex m)
    (s : Fin 3) (c : Slot 3) : (gridRelabel p k).val (p s, c) = k.val (s, c) := by
  change k.val (p.symm (p s), c) = k.val (s, c)
  rw [Equiv.symm_apply_apply]

theorem gridRelabel_action (m : ℕ) :
    gridRelabel (m := m) 1 = 1 ∧
    ∀ p q : Equiv.Perm (Fin 3), gridRelabel (m := m) (p * q) = gridRelabel p * gridRelabel q := by
  refine ⟨?_, ?_⟩
  · apply Equiv.ext
    intro k
    apply Subtype.ext
    funext a
    rfl
  · intro p q
    apply Equiv.ext
    intro k
    apply Subtype.ext
    funext a
    rfl

theorem gridCut_relabel {m : ℕ} (p : Equiv.Perm (Fin 3)) (k : GridVertex m)
    (stop : Prefix) : gridCut (gridRelabel p k) stop = gridCut k stop := by
  let mass (a : Vertex 3) := if a.2.val < stop.val then ((gridRelabel p k).val a).val else 0
  change ∑ a, mass a = _
  rw [← Equiv.sum_comp (vertexPerm p) mass]
  apply Finset.sum_congr rfl
  intro a _
  rcases a with ⟨s, c⟩
  change (if c.val < stop.val then ((gridRelabel p k).val (p s, c)).val else 0) =
    (if c.val < stop.val then (k.val (s, c)).val else 0)
  rw [gridRelabel_apply]

private theorem unionSupport_relabel {m : ℕ} (p : Equiv.Perm (Fin 3))
    (F : Finset (GridVertex m)) :
    (F.map (gridRelabel p).toEmbedding).biUnion (fun k => gridSupport k.val) =
      (F.biUnion fun k => gridSupport k.val).map (vertexPerm p).toEmbedding := by
  ext a
  constructor
  · intro member
    obtain ⟨l, hl, ha⟩ := Finset.mem_biUnion.mp member
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hl
    change a ∈ gridSupport (relabelData p k.val) at ha
    rw [gridSupport_relabelData] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_map.mpr ⟨b, Finset.mem_biUnion.mpr ⟨k, hk, hb⟩, rfl⟩
  · intro member
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp member
    obtain ⟨k, hk, hb⟩ := Finset.mem_biUnion.mp hb
    refine Finset.mem_biUnion.mpr ⟨gridRelabel p k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, ?_⟩
    change _ ∈ gridSupport (relabelData p k.val)
    rw [gridSupport_relabelData]
    exact Finset.mem_map.mpr ⟨b, hb, rfl⟩

theorem gridFace_action {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin 3)) (F : GridFace m) :
    IsGridFace (F.val.map (gridRelabel p).toEmbedding) ∧
      (F.val.map (gridRelabel p).toEmbedding = F.val → p = 1) := by
  refine ⟨⟨Finset.map_nonempty.mpr F.property.1,
    by simpa only [Finset.card_map] using F.property.2.1, ?_, ?_⟩, ?_⟩
  · rw [unionSupport_relabel]
    exact F.property.2.2.1.relabel p
  · intro k hk l hl stop
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hl
    simpa only [Equiv.toEmbedding_apply, gridCut_relabel] using F.property.2.2.2 a ha b hb stop
  · intro fixed
    apply Equiv.ext
    intro s
    obtain ⟨k, hk⟩ := F.property.1
    have existsSlot : ∃ c : Slot 3, (k.val (s, c)).val ≠ 0 := by
      by_contra! zero
      have hrow := k.property.1 s
      simp [zero] at hrow
      omega
    obtain ⟨c, hc⟩ := existsSlot
    have old : (s, c) ∈ F.val.biUnion (fun l => gridSupport l.val) :=
      Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    have new : (p s, c) ∈ F.val.biUnion (fun l => gridSupport l.val) := by
      rw [← fixed, unionSupport_relabel]
      exact Finset.mem_map.mpr ⟨(s, c), old, rfl⟩
    exact congrArg Prod.fst (F.property.2.2.1.1 _ new _ old rfl)


end FairDivision.BF.Addendum.SmallThreeGridModel
