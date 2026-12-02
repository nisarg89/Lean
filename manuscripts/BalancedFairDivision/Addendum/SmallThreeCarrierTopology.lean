import BalancedFairDivision.Addendum.SmallThreeConeCover
import BalancedFairDivision.Addendum.SmallThreeRoundingAction

/-! Exceptional carriers are finite cones over their induced rounding flag. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeCarrierTopology

open FairDivision.Topology FairDivision.Topology.NerveConnectivity
open SmallAgentFlag SmallThreeConeCover SmallThreeFlagConnectivity SmallThreeGridModel
open SmallThreeRoundingAction SmallThreeRoundingWeights

private def IsCarrierFace {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (T : Finset (Allocation 3 m)) : Prop :=
  (∀ A ∈ T, RoundsFace hm F A) ∨
    (ExceptionalMask hm F ∧ ∃ A ∈ T, ConeCandidate hm F A ∧
      ∀ B ∈ T, B = A ∨ RoundsFace hm F B)

private def carrierComplex {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    PreAbstractSimplicialComplex (Allocation 3 m) where
  faces := {T | T ∈ smallAllocationComplex 3 m ∧ IsCarrierFace hm F T}
  isRelLowerSet_faces := by
    intro T hT
    have lower := (smallAllocationComplex 3 m).isRelLowerSet_faces hT.1
    refine ⟨lower.1, fun U sub nonempty => ⟨lower.2 sub nonempty, ?_⟩⟩
    rcases hT.2 with base | ⟨exceptional, A, _, candidate, rest⟩
    · exact Or.inl (fun B hB => base B (sub hB))
    · by_cases included : A ∈ U
      · exact Or.inr ⟨exceptional, A, included, candidate, fun B hB => rest B (sub hB)⟩
      · left
        intro B hB
        exact (rest B (sub hB)).resolve_left (fun same => included (same ▸ hB))

private def carrierHomeomorph {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    simplicialRealization (carrierComplex hm F) ≃ₜ ↥(roundingCarrier hm F) where
  toFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  invFun x := ⟨x.val.val, x.val.property, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem oneClose_refl {m : ℕ} (A : Allocation 3 m) : OneClose A A := by
  intro s
  simp

private theorem oneClose_symm {m : ℕ} {A B : Allocation 3 m} (close : OneClose A B) :
    OneClose B A :=
  fun s => ⟨(close s).2, (close s).1⟩

private theorem singleton_flag {m : ℕ} {A : Allocation 3 m} (good : Good A) :
    ({A} : Finset (Allocation 3 m)) ∈ smallAllocationComplex 3 m := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
  · intro B hB
    rwa [Finset.mem_singleton.mp hB]
  · intro B hB C hC
    rw [Finset.mem_singleton.mp hB, Finset.mem_singleton.mp hC]
    exact oneClose_refl A

private theorem insert_candidate_flag {m : ℕ} (hm : 0 < m) (F : GridFace m)
    {A : Allocation 3 m} {T : Finset (Allocation 3 m)} (candidate : ConeCandidate hm F A)
    (flag : T ∈ smallAllocationComplex 3 m) (base : ∀ B ∈ T, RoundsFace hm F B) :
    insert A T ∈ smallAllocationComplex 3 m := by
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with rfl | former
    · exact candidate.1
    · exact flag.2.1 B former
  · intro B hB C hC
    rcases Finset.mem_insert.mp hB with rfl | formerB <;>
      rcases Finset.mem_insert.mp hC with rfl | formerC
    · exact oneClose_refl _
    · exact candidate.2 C (base C formerC)
    · exact oneClose_symm (candidate.2 B (base B formerB))
    · exact flag.2.2 B formerB C formerC

open Classical in
private noncomputable def outsideApices {m : ℕ} (hm : 0 < m) (F : GridFace m) :
    Finset (Allocation 3 m) :=
  Finset.univ.filter (fun A => ConeCandidate hm F A ∧ ¬ RoundsFace hm F A)

private theorem mem_outsideApices {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (A : Allocation 3 m) :
    A ∈ outsideApices hm F ↔ ConeCandidate hm F A ∧ ¬ RoundsFace hm F A := by
  classical
  simp [outsideApices]

private theorem carrier_is_cones {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (base : PreAbstractSimplicialComplex (Allocation 3 m))
    (base_faces : ∀ T : Finset (Allocation 3 m), T ∈ base ↔
      T ∈ smallAllocationComplex 3 m ∧ ∀ A ∈ T, RoundsFace hm F A)
    (baseNonempty : Nonempty (simplicialRealization base))
    (exceptional : ExceptionalMask hm F) :
    carrierComplex hm F = attachCones base (outsideApices hm F) := by
  classical
  ext T
  change (T ∈ smallAllocationComplex 3 m ∧ IsCarrierFace hm F T) ↔
    (T ∈ base ∨ ∃ a ∈ outsideApices hm F, T ∈ coneOn base a)
  constructor
  · rintro ⟨flag, rounds | ⟨_, A, _, candidate, rest⟩⟩
    · exact Or.inl ((base_faces T).mpr ⟨flag, rounds⟩)
    · by_cases Avalid : RoundsFace hm F A
      · left
        refine (base_faces T).mpr ⟨flag, fun B hB => ?_⟩
        exact (rest B hB).elim (fun same => same.symm ▸ Avalid) id
      · right
        refine ⟨A, (mem_outsideApices hm F A).mpr ⟨candidate, Avalid⟩, flag.1, ?_⟩
        by_cases H : (T.erase A).Nonempty
        · refine ⟨T.erase A, (base_faces _).mpr ⟨?_, ?_⟩, ?_⟩
          · exact ((smallAllocationComplex 3 m).isRelLowerSet_faces flag).2
              (Finset.erase_subset _ _) H
          · intro B hB
            obtain ⟨different, member⟩ := Finset.mem_erase.mp hB
            exact (rest B member).resolve_left different
          · intro B hB
            by_cases same : B = A
            · exact Finset.mem_insert.mpr (Or.inl same)
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same, hB⟩)
        · obtain ⟨x⟩ := baseNonempty
          refine ⟨finiteSimplexSupport x.val, x.property, ?_⟩
          intro B hB
          refine Finset.mem_insert.mpr (Or.inl ?_)
          by_contra different
          exact H ⟨B, Finset.mem_erase.mpr ⟨different, hB⟩⟩
  · rintro (hT | ⟨A, apex, hT⟩)
    · have baseT := (base_faces T).mp hT
      exact ⟨baseT.1, Or.inl baseT.2⟩
    · obtain ⟨candidate, _⟩ := (mem_outsideApices hm F A).mp apex
      obtain ⟨nonempty, U, hU, subset⟩ := hT
      have baseU := (base_faces U).mp hU
      have extend := insert_candidate_flag hm F candidate baseU.1 baseU.2
      refine ⟨((smallAllocationComplex 3 m).isRelLowerSet_faces extend).2 subset nonempty, ?_⟩
      have rest (B : Allocation 3 m) (hB : B ∈ T) : B = A ∨ RoundsFace hm F B :=
        (Finset.mem_insert.mp (subset hB)).imp_right (baseU.2 B)
      by_cases present : A ∈ T
      · exact Or.inr ⟨exceptional, A, present, candidate, rest⟩
      · exact Or.inl (fun B hB => (rest B hB).resolve_left (fun same => present (same ▸ hB)))

/-- Attach the exceptional cones to their operationally connected base. -/
theorem roundingCarrier_nullConnected_of_base {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (base : PreAbstractSimplicialComplex (Allocation 3 m))
    (base_faces : ∀ T : Finset (Allocation 3 m), T ∈ base ↔
      T ∈ smallAllocationComplex 3 m ∧ ∀ A ∈ T, RoundsFace hm F A)
    (connectedZero : NullConnectedSpace 0 (simplicialRealization base))
    (connectedOne : ¬ ExceptionalMask hm F → NullConnectedSpace 1 (simplicialRealization base))
    (coneExists : ExceptionalMask hm F → ∃ A, ConeCandidate hm F A) :
    NullConnectedSpace 1 ↥(roundingCarrier hm F) := by
  classical
  apply NullConnectedSpace.ofHomotopyEquiv (carrierHomeomorph hm F).toHomotopyEquiv
  by_cases exceptional : ExceptionalMask hm F
  · rw [carrier_is_cones hm F base base_faces connectedZero.1 exceptional]
    by_cases fresh : (outsideApices hm F).Nonempty
    · refine attachCones_nullConnected base _ connectedZero fresh ?_
      intro A member baseA
      exact ((mem_outsideApices hm F A).mp member).2
        ((base_faces _).mp baseA |>.2 A (Finset.mem_singleton_self A))
    · have empty := Finset.not_nonempty_iff_eq_empty.mp fresh
      have equals : attachCones base (outsideApices hm F) = base := by
        ext T
        change (T ∈ base ∨ ∃ a ∈ outsideApices hm F, T ∈ coneOn base a) ↔ T ∈ base
        simp [empty]
      rw [equals]
      obtain ⟨A, candidate⟩ := coneExists exceptional
      have rounding : RoundsFace hm F A := by
        by_contra no
        exact fresh ⟨A, (mem_outsideApices hm F A).mpr ⟨candidate, no⟩⟩
      apply apex_nullConnected (v := A)
      · refine (base_faces _).mpr ⟨singleton_flag candidate.1, ?_⟩
        intro B hB
        rwa [Finset.mem_singleton.mp hB]
      · intro T hT
        have baseT := (base_faces T).mp hT
        refine (base_faces _).mpr ⟨insert_candidate_flag hm F candidate baseT.1 baseT.2, ?_⟩
        intro B hB
        rcases Finset.mem_insert.mp hB with rfl | old
        · exact rounding
        · exact baseT.2 B old
  · have equal : carrierComplex hm F = base := by
      ext T
      change (T ∈ smallAllocationComplex 3 m ∧ IsCarrierFace hm F T) ↔ T ∈ base
      rw [base_faces T]
      simp [IsCarrierFace, exceptional]
    rw [equal]
    exact connectedOne exceptional


end FairDivision.BF.Addendum.SmallThreeCarrierTopology
