import BalancedFairDivision.Addendum.SmallThreeFlagPaths
import FairDivision.Topology.NerveConnectivity.OperationalOpenCoverGluing

/-! Connected-link vertex attachments fill loops in finite rounding flags. -/

set_option autoImplicit false
set_option linter.deprecated false

namespace FairDivision.BF.Addendum.SmallThreeFlagConnectivity

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open SmallThreeFlagPaths ThreeAgentRoundingClassification
open scoped Classical unitInterval

variable {V : Type*} [Fintype V] [DecidableEq V]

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

private def vertexStar (K : PreAbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {F | F.Nonempty ∧ insert v F ∈ K}
  isRelLowerSet_faces := by
    intro F hF
    refine ⟨hF.1, fun G hGF hG => ⟨hG, ?_⟩⟩
    exact (K.isRelLowerSet_faces hF.2).2 (Finset.insert_subset_insert v hGF)
      (Finset.insert_nonempty _ _)

omit [Fintype V] in
private theorem vertexStar_le (K : PreAbstractSimplicialComplex V) (v : V) : vertexStar K v ≤ K :=
  fun _ hF => (K.isRelLowerSet_faces hF.2).2 (Finset.subset_insert _ _) hF.1

private theorem vertexStar_nullConnected (K : PreAbstractSimplicialComplex V) (v : V) (hv : {v} ∈ K) :
    NullConnectedSpace 1 (simplicialRealization (vertexStar K v)) := by
  apply apex_nullConnected (v := v)
  · refine ⟨Finset.singleton_nonempty _, ?_⟩
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)] using hv
  · intro F hF
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    simpa only [Finset.insert_idem] using hF.2

private theorem flagOn_singleton (adjacent : V → V → Bool) (v : V) :
    NullConnectedSpace 1 (simplicialRealization (flagOn adjacent [v])) := by
  apply apex_nullConnected (v := v)
  · change ({v} : Finset V).Nonempty ∧ _
    exact ⟨Finset.singleton_nonempty _, by simp, by simp [Set.Pairwise]⟩
  · intro F hF
    have members : F ⊆ {v} := by
      intro w hw
      simpa only [Finset.mem_singleton, List.mem_singleton] using hF.2.1 w hw
    obtain ⟨w, hw⟩ := hF.1
    have equal : w = v := Finset.mem_singleton.mp (members hw)
    have contains : v ∈ F := equal ▸ hw
    simpa only [Finset.insert_eq_of_mem contains] using hF

theorem attachment_flag_simplyConnected (adjacent : V → V → Bool) (vertices : List V)
    (symm : ∀ a b, adjacent a b = adjacent b a)
    (attach : Attachment adjacent vertices) :
    NullConnectedSpace 1 (simplicialRealization (flagOn adjacent vertices)) := by
  induction attach with
  | point v => exact flagOn_singleton adjacent v
  | @attach graph v vertexMem rooted _ ih =>
    let rest := graph.filter fun w => decide (w ≠ v)
    let K := flagOn adjacent graph
    let old := flagOn adjacent rest
    let star := vertexStar K v
    have oldConnected : NullConnectedSpace 1 (simplicialRealization old) := ih
    have starConnected : NullConnectedSpace 1 (simplicialRealization star) := by
      apply vertexStar_nullConnected
      change ({v} : Finset V).Nonempty ∧ _
      exact ⟨Finset.singleton_nonempty _, by simpa, by simp [Set.Pairwise]⟩
    have parts : K = old ⊔ star := by
      ext F
      change F ∈ K ↔ F ∈ old ∨ F ∈ star
      constructor
      · intro hF
        by_cases present : v ∈ F
        · exact Or.inr ⟨hF.1, by rwa [Finset.insert_eq_of_mem present]⟩
        · refine Or.inl ⟨hF.1, ?_, hF.2.2⟩
          intro w hw
          exact List.mem_filter.mpr ⟨hF.2.1 w hw, decide_eq_true (fun eq => present (eq ▸ hw))⟩
      · rintro (hF | hF)
        · exact ⟨hF.1, fun w hw => (List.mem_filter.mp (hF.2.1 w hw)).1, hF.2.2⟩
        · exact vertexStar_le K v hF
    have overlap : old ⊓ star = flagOn adjacent (rest.filter (adjacent v)) := by
      ext F
      change (F ∈ old ∧ F ∈ star) ↔ F ∈ flagOn adjacent (rest.filter (adjacent v))
      constructor
      · rintro ⟨oldF, starF⟩
        refine ⟨oldF.1, ?_, oldF.2.2⟩
        intro w hw
        have restMem := oldF.2.1 w hw
        have distinct : w ≠ v := of_decide_eq_true (List.mem_filter.mp restMem).2
        have together := starF.2.2.2
        exact List.mem_filter.mpr ⟨restMem, together (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hw) distinct.symm⟩
      · intro hF
        refine ⟨⟨hF.1, fun w hw => (List.mem_filter.mp (hF.2.1 w hw)).1, hF.2.2⟩,
          hF.1, Finset.insert_nonempty _ _, ?_, ?_⟩
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | member
          · exact vertexMem
          · exact (List.mem_filter.mp (List.mem_filter.mp (hF.2.1 w member)).1).1
        · intro a ha b hb distinct
          rcases Finset.mem_insert.mp ha with rfl | aMem <;>
            rcases Finset.mem_insert.mp hb with rfl | bMem
          · exact (distinct rfl).elim
          · exact (List.mem_filter.mp (hF.2.1 b bMem)).2
          · rw [symm]
            exact (List.mem_filter.mp (hF.2.1 a aMem)).2
          · exact hF.2.2 aMem bMem distinct
    have linkConnected : NullConnectedSpace 0 (simplicialRealization (old ⊓ star)) := by
      rw [overlap]
      exact rooted_flag_pathConnected adjacent (rest.filter (adjacent v)) symm rooted
    rw [show flagOn adjacent graph = old ⊔ star from parts]
    exact operationalBinaryGluing_of_openCover 1 (by decide) old star oldConnected
      starConnected linkConnected


end FairDivision.BF.Addendum.SmallThreeFlagConnectivity
