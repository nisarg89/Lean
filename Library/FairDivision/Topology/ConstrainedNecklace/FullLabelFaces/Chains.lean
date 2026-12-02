import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
import FairDivision.Topology.ConstrainedNecklace.FullLabelFaces.Weights
import FairDivision.Topology.NerveConnectivity.BarycentricInverseSimplex
import FairDivision.Topology.FiniteSimplexRestriction

/-! Restrict barycentric subdivision coordinates to full-label faces. -/

set_option autoImplicit false

namespace FairDivision.Topology.ConstrainedNecklace.FullLabelFaces

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open FairDivision.Topology.ConstrainedNecklace.Configuration
open FairDivision.Topology.FiniteOrderComplex
open scoped BigOperators

private noncomputable def selectedFaces (n : ℕ) : Finset (Finset (Vertex n)) := by
  classical
  exact Finset.univ.filter (fun F => Allowed F ∧ FullLabels F)

private theorem mem_selectedFaces {n : ℕ} (F : Finset (Vertex n)) :
    F ∈ selectedFaces n ↔ Allowed F ∧ FullLabels F := by
  classical
  simp [selectedFaces]

private theorem selectedMass_pos {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) :
    0 < finiteSimplexMass (selectedFaces n) (barycentricInverseSimplex x.val) :=
  finiteSimplexMass_pos_of_mem _ _
    ((mem_selectedFaces (supportFace hn x).val).mpr (supportFace hn x).property)
    (faceInverseWeight_support_pos x.val)

private noncomputable def restrictedInverse {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) :=
  finiteSimplexRestrict (selectedFaces n)
    ⟨barycentricInverseSimplex x.val, selectedMass_pos hn x⟩

private theorem restrictedInverse_continuous {n : ℕ} (hn : 0 < n) :
    Continuous (restrictedInverse (n := n) hn) := by
  have hinv : Continuous (fun x : ↥(slice n) => barycentricInverseSimplex x.val) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro F
    exact (faceInverseWeight_continuous F).comp continuous_subtype_val
  exact (finiteSimplexRestrict_continuous _).comp (hinv.subtype_mk _)

private noncomputable def chainWeights {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) :
    {w : AllowedFace n → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  refine ⟨fun F => (restrictedInverse hn x).val F.val,
    fun F => (restrictedInverse hn x).property.1 F.val, ?_⟩
  calc
    _ = ∑ F : Finset (Vertex n), (restrictedInverse hn x).val F := by
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
      intro F outside
      have hF : F ∉ selectedFaces n := by
        intro h
        exact outside ⟨⟨F, (mem_selectedFaces F).mp h⟩, rfl⟩
      simp only [restrictedInverse, finiteSimplexRestrict, ite_eq_right hF]
    _ = 1 := (restrictedInverse hn x).property.2

private theorem mem_chainWeights_support {n : ℕ} (hn : 0 < n) (x : ↥(slice n))
    (F : AllowedFace n) : F ∈ finiteSimplexSupport (chainWeights hn x) ↔
      0 < faceInverseWeight F.val x.val := by
  refine (mem_finiteSimplexSupport_iff (chainWeights hn x) F).trans ?_
  change 0 < (restrictedInverse hn x).val F.val ↔ _
  rw [restrictedInverse, finiteSimplexRestrict_pos_iff]
  exact and_iff_right ((mem_selectedFaces F.val).mpr F.property)

/-- The positive face chain of an equal-length source point, with full-label
coordinates renormalized. -/
noncomputable def sliceToAllowedChains {n : ℕ} (hn : 0 < n) :
    C(↥(slice n), OrderPoint (AllowedFace n)) := by
  refine ⟨fun x => ⟨chainWeights hn x, ?_⟩, ?_⟩
  · change finiteSimplexSupport (chainWeights hn x) ∈ orderComplex (AllowedFace n)
    refine (mem_orderComplex_iff _).mpr ⟨finiteSimplexSupport_nonempty _, ?_⟩
    intro F hF G hG
    exact faceInverseWeight_positive_comparable x.val F.val G.val
      ((mem_chainWeights_support hn x F).mp hF) ((mem_chainWeights_support hn x G).mp hG)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro F
    exact ((continuous_apply F.val).comp continuous_subtype_val).comp
      (restrictedInverse_continuous hn)

theorem supportFace_mem_source_chain {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) :
    supportFace hn x ∈ finiteSimplexSupport (sliceToAllowedChains hn x).val :=
  (mem_chainWeights_support hn x _).mpr (faceInverseWeight_support_pos x.val)

theorem source_chain_le_supportFace {n : ℕ} (hn : 0 < n) (x : ↥(slice n))
    (F : AllowedFace n) (hF : F ∈ finiteSimplexSupport (sliceToAllowedChains hn x).val) :
    F ≤ supportFace hn x := by
  intro u hu
  exact faceInverseWeight_pos_mem_support x.val F.val
    ((mem_chainWeights_support hn x F).mp hF) hu

private theorem selectedFaces_relabel {n : ℕ} (perm : Equiv.Perm (Fin n)) :
    (selectedFaces n).map (Equiv.finsetCongr (vertexPerm perm)).toEmbedding = selectedFaces n := by
  ext F
  constructor
  · intro h
    obtain ⟨G, hG, heq⟩ := Finset.mem_map.mp h
    let old : AllowedFace n := ⟨G, (mem_selectedFaces G).mp hG⟩
    have hval : (relabelFace perm old).val = F := heq
    rw [← hval, mem_selectedFaces]
    exact (relabelFace perm old).property
  · intro h
    let new : AllowedFace n := ⟨F, (mem_selectedFaces F).mp h⟩
    let old := (relabelFace perm).symm new
    exact Finset.mem_map.mpr ⟨old.val, (mem_selectedFaces _).mpr old.property,
      congrArg Subtype.val ((relabelFace perm).apply_symm_apply new)⟩

private theorem selectedMass_relabel {n : ℕ} (perm : Equiv.Perm (Fin n)) (x : Weights n) :
    finiteSimplexMass (selectedFaces n) (barycentricInverseSimplex (relabel perm x)) =
      finiteSimplexMass (selectedFaces n) (barycentricInverseSimplex x) := by
  unfold finiteSimplexMass
  conv_lhs => rw [← selectedFaces_relabel perm]
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro F _
  exact inverse_weight_relabel perm F x

private theorem sourceChainCoord {n : ℕ} (hn : 0 < n) (x : ↥(slice n)) (F : AllowedFace n) :
    (sliceToAllowedChains hn x).val.val F = faceInverseWeight F.val x.val /
      finiteSimplexMass (selectedFaces n) (barycentricInverseSimplex x.val) := by
  change (restrictedInverse hn x).val F.val = _
  simp only [restrictedInverse, finiteSimplexRestrict,
    ite_eq_left ((mem_selectedFaces F.val).mpr F.property)]
  rfl

theorem sliceToAllowedChains_relabel {n : ℕ} (hn : 0 < n) (perm : Equiv.Perm (Fin n))
    (x : ↥(slice n)) (F : AllowedFace n) :
    (sliceToAllowedChains hn ⟨relabel perm x.val, relabel_mem_slice perm x.property⟩).val.val
      (relabelFace perm F) = (sliceToAllowedChains hn x).val.val F := by
  rw [sourceChainCoord, sourceChainCoord]
  simp only [relabelFace_val, inverse_weight_relabel, selectedMass_relabel]

theorem exists_slice_to_allowed_chains {n : ℕ} (hn : 0 < n) :
    ∃ toChain : C(↥(slice n), OrderPoint (AllowedFace n)),
      (∀ x, ∃ F ∈ finiteSimplexSupport (toChain x).val,
        F.val = finiteSimplexSupport x.val ∧
        ∀ G ∈ finiteSimplexSupport (toChain x).val, G ≤ F) ∧
      ∀ (perm : Equiv.Perm (Fin n)) (x : ↥(slice n)) (F G : AllowedFace n),
        G.val = F.val.map (vertexPerm perm).toEmbedding →
        (toChain ⟨relabel perm x.val, relabel_mem_slice perm x.property⟩).val.val G =
          (toChain x).val.val F := by
  refine ⟨sliceToAllowedChains hn, ?_, ?_⟩
  · intro x
    exact ⟨supportFace hn x, supportFace_mem_source_chain hn x, rfl,
      source_chain_le_supportFace hn x⟩
  · intro perm x F G hG
    have h : G = relabelFace perm F := Subtype.ext hG
    rw [h]
    exact sliceToAllowedChains_relabel hn perm x F

end FairDivision.Topology.ConstrainedNecklace.FullLabelFaces
