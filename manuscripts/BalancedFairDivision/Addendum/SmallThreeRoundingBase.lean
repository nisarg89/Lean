import BalancedFairDivision.Addendum.SmallThreeRoundingBaseModel
import BalancedFairDivision.Addendum.SmallThreeRoundingEdges
import FairDivision.Finite.GraphCertificateMaps
import FairDivision.Topology.FlagComplexConnectivity
import BalancedFairDivision.Addendum.SmallThreeRoundingEncoding

/-! Connectivity of the flag complex of actual roundings of a grid face. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingBase

open FairDivision FairDivision.Topology.NerveConnectivity
open SmallAgentFlag SmallThreeGridModel SmallThreeRoundingWeights SmallThreeRoundingAction
open FairDivision.Topology.FlagComplexConnectivity FairDivision.Topology.FlagComplexConnectivity SmallThreeRoundingMasks FairDivision.Topology.SimplicialCones
open ThreeAgentRoundingClassification FairDivision.Finite.GraphCertificates SmallThreeRoundingEncoding

private theorem oneClose_self {m : ℕ} (A : Allocation 3 m) : OneClose A A := by
  intro s
  simp

private theorem oneClose_symm {m : ℕ} {A B : Allocation 3 m}
    (h : OneClose A B) : OneClose B A := fun s => (h s).symm

/-- A rounding compatible with every other rounding is an apex of the rounding complex. -/
theorem base_connected_one_of_candidate {m : ℕ} (hm : 0 < m) (F : GridFace m)
    {A : Allocation 3 m} (candidate : ConeCandidate hm F A) (rounding : RoundsFace hm F A) :
    NullConnectedSpace 1 (simplicialRealization (baseComplex hm F)) := by
  classical
  apply apex_nullConnected (v := A)
  · refine ⟨⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · simpa only [Finset.mem_singleton, forall_eq] using candidate.1
    · simp only [Finset.mem_singleton, forall_eq]
      exact oneClose_self A
    · simpa only [Finset.mem_singleton, forall_eq] using rounding
  · intro S hS
    have extendRounds (B : Allocation 3 m) (hB : B ∈ insert A S) : RoundsFace hm F B := by
      rcases Finset.mem_insert.mp hB with rfl | old
      · exact rounding
      · exact hS.2 _ old
    refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, extendRounds⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | old
      · exact candidate.1
      · exact hS.1.2.1 _ old
    · intro B hB C hC
      rcases Finset.mem_insert.mp hB with rfl | oldB
      · exact candidate.2 _ (extendRounds _ hC)
      rcases Finset.mem_insert.mp hC with rfl | oldC
      · exact oneClose_symm (candidate.2 _ (hS.2 _ oldB))
      · exact hS.1.2.2 _ oldB _ oldC

private noncomputable def allocationEdge {m : ℕ} (A B : Allocation 3 m) : Bool :=
  open Classical in decide (A ≠ B ∧ OneClose A B)

private theorem allocationEdge_iff {m : ℕ} (A B : Allocation 3 m) :
    allocationEdge A B = true ↔ A ≠ B ∧ OneClose A B := by
  simp [allocationEdge]

private theorem allocationEdge_symm {m : ℕ} (A B : Allocation 3 m) :
    allocationEdge A B = allocationEdge B A := by
  apply Bool.eq_iff_iff.mpr
  rw [allocationEdge_iff, allocationEdge_iff]
  exact ⟨fun h => ⟨h.1.symm, oneClose_symm h.2⟩, fun h => ⟨h.1.symm, oneClose_symm h.2⟩⟩

private theorem flagOn_eq_base {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (vertices : List (Allocation 3 m)) (members : ∀ A, A ∈ vertices ↔ RoundsFace hm F A) :
    flagOn allocationEdge vertices = baseComplex hm F := by
  ext S
  change (S.Nonempty ∧ (∀ A ∈ S, A ∈ vertices) ∧
    (S : Set (Allocation 3 m)).Pairwise (fun A B => allocationEdge A B = true)) ↔
    S ∈ smallAllocationComplex 3 m ∧ ∀ A ∈ S, RoundsFace hm F A
  constructor
  · rintro ⟨nonempty, hVertices, hEdges⟩
    have rounds (A : Allocation 3 m) (hA : A ∈ S) : RoundsFace hm F A :=
      (members A).1 (hVertices A hA)
    refine ⟨⟨nonempty, fun A hA => ⟨(rounds A hA).1,
      (roundingFace_geometry hm F).2 A (rounds A hA)⟩, ?_⟩, rounds⟩
    intro A hA B hB
    by_cases same : A = B
    · subst B
      exact oneClose_self A
    · exact ((allocationEdge_iff A B).1 (hEdges hA hB same)).2
  · rintro ⟨hSmall, rounds⟩
    refine ⟨hSmall.1, fun A hA => (members A).2 (rounds A hA), ?_⟩
    intro A hA B hB different
    exact (allocationEdge_iff A B).2 ⟨different, hSmall.2.2 A hA B hB⟩

private theorem base_connectivity {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    NullConnectedSpace 0 (simplicialRealization (baseComplex hm F)) ∧
      (¬ ExceptionalMask hm F → NullConnectedSpace 1 (simplicialRealization (baseComplex hm F))) := by
  classical
  rcases roundingFace_encoding hm F with clique | encoded
  · obtain ⟨A, hA⟩ := (roundingFace_geometry hm F).1
    have candidate : ConeCandidate hm F A :=
      ⟨⟨hA.1, (roundingFace_geometry hm F).2 A hA⟩, fun B hB => clique A B hA hB⟩
    have one := base_connected_one_of_candidate hm F candidate hA
    exact ⟨one.mono (by decide), fun _ => one⟩
  · obtain ⟨l, support, quota, lift, positive, bounded, admissible, rounds, close, exception⟩ := encoded
    have edgeMap (a b : Assignment l) : allocationEdge (lift a) (lift b) = edge a b := by
      apply Bool.eq_iff_iff.mpr
      rw [allocationEdge_iff, edge_iff, close, lift.injective.ne_iff]
    have members (A : Allocation 3 m) :
        A ∈ (vertices support quota).map lift ↔ RoundsFace hm F A := by
      rw [List.mem_map, rounds]
    rw [← flagOn_eq_base hm F _ members]
    obtain ⟨rooted, attachment⟩ := three_round support quota positive bounded admissible
    refine ⟨rooted_flag_pathConnected _ _ allocationEdge_symm
      (FairDivision.Finite.GraphCertificates.rooted_map lift edgeMap rooted), ?_⟩
    intro ordinary
    have nonexceptional : ¬ exceptional support quota = true := fun hex => ordinary (exception hex)
    have attachments : Attachment edge (vertices support quota) := by
      simpa only [ite_eq_right nonexceptional] using attachment
    exact attachment_flag_simplyConnected _ _ allocationEdge_symm
      (FairDivision.Finite.GraphCertificates.attachment_map lift edgeMap attachments)

theorem base_connected_zero {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    NullConnectedSpace 0 (simplicialRealization (baseComplex hm F)) :=
  (base_connectivity hm F).1

theorem base_connected_one {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (ordinary : ¬ ExceptionalMask hm F) :
    NullConnectedSpace 1 (simplicialRealization (baseComplex hm F)) :=
  (base_connectivity hm F).2 ordinary


end FairDivision.BF.Addendum.SmallThreeRoundingBase
