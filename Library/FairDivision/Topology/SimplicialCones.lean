import FairDivision.Topology.FiniteSimplexSegment
import FairDivision.Topology.NerveConnectivity.OperationalOpenCoverGluing

/-! Contractions and finite attachments of simplicial cones. -/

set_option autoImplicit false

namespace FairDivision.Topology.SimplicialCones

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open scoped unitInterval

section Contraction

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.deprecated false in
theorem apex_nullConnected (K : PreAbstractSimplicialComplex V) (v : V)
    (hv : {v} ∈ K) (extend : ∀ F : Finset V, F ∈ K → insert v F ∈ K) :
    NullConnectedSpace 1 (simplicialRealization K) := by
  let S := simplicialRealization K
  let apex := stdSimplex.vertex (S := ℝ) v
  have apexMem : apex ∈ S := by
    change finiteSimplexSupport (stdSimplex.vertex (S := ℝ) v) ∈ K
    rwa [finiteSimplexSupport_vertex]
  let p : S := ⟨apex, apexMem⟩
  let segment (tx : I × S) : S := by
    refine ⟨finiteSimplexSegment tx.2.val apex tx.1, ?_⟩
    apply (K.isRelLowerSet_faces (extend _ tx.2.property)).2
    · intro a ha
      have member := finiteSimplexSegment_support_subset tx.2.val apex tx.1 ha
      simpa only [Finset.mem_union, Finset.mem_insert, or_comm, apex,
        finiteSimplexSupport_vertex, Finset.mem_singleton] using member
    · exact finiteSimplexSupport_nonempty _
  have contraction : (ContinuousMap.id S).Homotopic (ContinuousMap.const S p) := by
    refine ⟨{toFun := segment, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_}⟩
    · apply Continuous.subtype_mk
      exact finiteSimplexSegment_continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))
    · intro x
      exact Subtype.ext (finiteSimplexSegment_zero x.val apex)
    · intro x
      exact Subtype.ext (finiteSimplexSegment_one x.val apex)
  exact ⟨⟨p⟩, fun _ _ f => ⟨p, by simpa using contraction.comp (ContinuousMap.Homotopic.refl f)⟩⟩

end Contraction

variable {V : Type*} [DecidableEq V]

def coneOn (base : PreAbstractSimplicialComplex V) (a : V) : PreAbstractSimplicialComplex V where
  faces := {F | F.Nonempty ∧ ∃ T : Finset V, T ∈ base ∧ F ⊆ insert a T}
  isRelLowerSet_faces := by
    intro F hF
    obtain ⟨hne, T, hT, held⟩ := hF
    exact ⟨hne, fun _ hGF hG => ⟨hG, T, hT, hGF.trans held⟩⟩

def attachCones (base : PreAbstractSimplicialComplex V) (apices : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {F | F ∈ base ∨ ∃ a ∈ apices, F ∈ coneOn base a}
  isRelLowerSet_faces := by
    intro F hF
    rcases hF with baseFace | ⟨a, ha, coneFace⟩
    · have lower := base.isRelLowerSet_faces baseFace
      exact ⟨lower.1, fun _ sub nonempty => Or.inl (lower.2 sub nonempty)⟩
    · have lower := (coneOn base a).isRelLowerSet_faces coneFace
      exact ⟨lower.1, fun _ sub nonempty => Or.inr ⟨a, ha, lower.2 sub nonempty⟩⟩

private theorem base_le_cone (base : PreAbstractSimplicialComplex V) (a : V) : base ≤ coneOn base a :=
  fun F hF => ⟨(base.isRelLowerSet_faces hF).1, F, hF, Finset.subset_insert _ _⟩

private theorem attachCones_insert (base : PreAbstractSimplicialComplex V) (a : V) (apices : Finset V) :
    attachCones base (insert a apices) = attachCones base apices ⊔ coneOn base a := by
  ext F
  change (F ∈ base ∨ ∃ b ∈ insert a apices, F ∈ coneOn base b) ↔
    (F ∈ base ∨ ∃ b ∈ apices, F ∈ coneOn base b) ∨ F ∈ coneOn base a
  constructor
  · rintro (baseFace | ⟨b, hb, coneFace⟩)
    · exact Or.inl (Or.inl baseFace)
    · rcases Finset.mem_insert.mp hb with rfl | old
      · exact Or.inr coneFace
      · exact Or.inl (Or.inr ⟨b, old, coneFace⟩)
  · rintro ((baseFace | ⟨b, hb, coneFace⟩) | coneFace)
    · exact Or.inl baseFace
    · exact Or.inr ⟨b, Finset.mem_insert_of_mem hb, coneFace⟩
    · exact Or.inr ⟨a, Finset.mem_insert_self _ _, coneFace⟩

private theorem attachCones_overlap (base : PreAbstractSimplicialComplex V) (apices : Finset V)
    (a : V) (new : a ∉ apices) (outside : ({a} : Finset V) ∉ base) :
    attachCones base apices ⊓ coneOn base a = base := by
  ext F
  change ((F ∈ base ∨ ∃ b ∈ apices, F ∈ coneOn base b) ∧ F ∈ coneOn base a) ↔ F ∈ base
  constructor
  · rintro ⟨prior, coneA⟩
    rcases prior with hb | ⟨b, hb, coneB⟩
    · exact hb
    · obtain ⟨_, T, hT, subB⟩ := coneB
      have notMem : a ∉ F := by
        intro ha
        rcases Finset.mem_insert.mp (subB ha) with equal | inside
        · exact new (equal.symm ▸ hb)
        · exact outside ((base.isRelLowerSet_faces hT).2
            (Finset.singleton_subset_iff.mpr inside) (Finset.singleton_nonempty _))
      obtain ⟨hne, U, hU, subA⟩ := coneA
      refine (base.isRelLowerSet_faces hU).2 ?_ hne
      intro v hv
      rcases Finset.mem_insert.mp (subA hv) with rfl | inside
      · exact (notMem hv).elim
      · exact inside
  · intro hF
    exact ⟨Or.inl hF, base_le_cone base a hF⟩

theorem attachCones_nullConnected [Fintype V] (base : PreAbstractSimplicialComplex V) (apices : Finset V)
    (connected : NullConnectedSpace 0 (simplicialRealization base)) (hne : apices.Nonempty)
    (outside : ∀ a ∈ apices, ({a} : Finset V) ∉ base) :
    NullConnectedSpace 1 (simplicialRealization (attachCones base apices)) := by
  have coneConnected (a : V) : NullConnectedSpace 1 (simplicialRealization (coneOn base a)) := by
    apply apex_nullConnected (v := a)
    · obtain ⟨point⟩ := connected.1
      exact ⟨Finset.singleton_nonempty _, finiteSimplexSupport point.val, point.property,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    · intro F hF
      obtain ⟨_, T, hT, sub⟩ := hF
      refine ⟨Finset.insert_nonempty _ _, T, hT, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | member
      · exact Finset.mem_insert_self _ _
      · exact sub member
  revert hne outside
  induction apices using Finset.induction_on with
  | empty => simp
  | @insert a prior new ih =>
    intro _ outside
    rw [attachCones_insert]
    by_cases ne : prior.Nonempty
    · apply operationalBinaryGluing_of_openCover 1 (by decide)
      · exact ih ne (fun b hb => outside b (Finset.mem_insert_of_mem hb))
      · exact coneConnected a
      · rw [attachCones_overlap base prior a new (outside a (Finset.mem_insert_self _ _))]
        exact connected
    · have noApex : prior = ∅ := Finset.not_nonempty_iff_eq_empty.mp ne
      subst prior
      have empty : attachCones base ∅ = base := by
        ext F
        change (F ∈ base ∨ ∃ b ∈ (∅ : Finset V), F ∈ coneOn base b) ↔ F ∈ base
        simp
      rw [empty, sup_eq_right.mpr (base_le_cone base a)]
      exact coneConnected a


end FairDivision.Topology.SimplicialCones
