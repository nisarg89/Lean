import FairDivision.Topology.ThreeTorusObstruction.FundamentalCover
import BalancedFairDivision.Addendum.FourAgentParentDouble

/-! Descend the doubled parent cylinder to the period-two circle. -/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FairDivision.Topology.ThreeTorusObstruction

open FairDivision FourAgentTorusAssembly FourAgentObstructionModel FairDivision.Finite.ProjectionRanking.WeightModel

private theorem coe_parent_add_half (z : AddCircle (2 : ℝ)) :
    ((parentCoordinate z + 1 : ℝ) : AddCircle (2 : ℝ)) = z + ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  rw [AddCircle.coe_add, coe_parentCoordinate]

private theorem coe_parent_sub_half (z : AddCircle (2 : ℝ)) :
    ((parentCoordinate z - 1 : ℝ) : AddCircle (2 : ℝ)) = z + ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  calc
    _ = ((parentCoordinate z - 1 + 2 : ℝ) : AddCircle (2 : ℝ)) :=
      (AddCircle.coe_add_period 2 _).symm
    _ = ((parentCoordinate z + 1 : ℝ) : AddCircle (2 : ℝ)) := by
      apply congrArg (fun u : ℝ => (u : AddCircle (2 : ℝ)))
      ring
    _ = _ := coe_parent_add_half z
/-- Close the doubled cylinder to a torus and retain all three relabeling laws. -/
theorem double_parent_cylinder {m : ℕ}
    (H : C(FairDivision.Finite.ProjectionRanking.Model.ParentCylinder, AllocationFlagRealization m)) (hc : ChildEquivariant H)
    (hp : ∀ u v, (H (v, u, endTime)).1 =
      relabelWeights (relabelAllocation parentPermutation) (H (u, v, startTime)).1) :
    ∃ F : C(ThreeTorus, AllocationFlagRealization m), AllocationEquivariant F := by
  let F : ThreeTorus → AllocationFlagRealization m := fun x =>
    doubleParent H (x.1, x.2.1, parentCoordinate x.2.2)
  have onCover (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : ℝ) (ht : t ∈ Set.Icc 0 2) :
      F (u, v, (t : AddCircle (2 : ℝ))) = doubleParent H (u, v, t) := by
    change doubleParent H (u, v, parentCoordinate (t : AddCircle (2 : ℝ))) = _
    by_cases hlt : t < 2
    · rw [parentCoordinate_coe (show t ∈ Set.Ico 0 2 from ⟨ht.1, hlt⟩)]
    · have htTwo : t = 2 := le_antisymm ht.2 (le_of_not_gt hlt)
      subst t
      have hz : ((2 : ℝ) : AddCircle (2 : ℝ)) = ((0 : ℝ) : AddCircle (2 : ℝ)) :=
        AddCircle.coe_period (2 : ℝ)
      rw [hz, parentCoordinate_coe (show (0 : ℝ) ∈ Set.Ico 0 2 from ⟨le_rfl, by norm_num⟩)]
      exact (doubleParent_endpoints H hp u v).symm
  have hCont : Continuous F := by
    apply parentCover_quotient.continuous_iff.2
    have hFun : F ∘ parentCover = fun x : ParentCover => doubleParent H (x.1, x.2.1, x.2.2.val) := by
      funext x
      exact onCover x.1 x.2.1 x.2.2.val x.2.2.property
    rw [hFun]
    exact (continuous_doubleParent H hp).comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  refine ⟨⟨F, hCont⟩, ?_, ?_, ?_⟩
  · rintro ⟨u, v, z⟩
    exact congrArg Subtype.val (doubleParent_left H hc hp u v (parentCoordinate z))
  · rintro ⟨u, v, z⟩
    exact congrArg Subtype.val (doubleParent_right H hc hp u v (parentCoordinate z))
  · rintro ⟨u, v, z⟩
    change (F (v, u, z + ((1 : ℝ) : AddCircle (2 : ℝ)))).1 =
      (relabelFlag parentPermutation (doubleParent H (u, v, parentCoordinate z))).1
    apply congrArg Subtype.val
    let t := parentCoordinate z
    have ht : t ∈ Set.Ico 0 2 := parentCoordinate_mem z
    by_cases h : t ≤ 1
    · have hBound : t + 1 ∈ Set.Icc 0 2 := ⟨by linarith [ht.1], by linarith⟩
      rw [← coe_parent_add_half z, onCover v u (t + 1) hBound,
        doubleParent_high H hp v u (t + 1) (by linarith [ht.1]), doubleParent_low H u v t h]
      rw [add_sub_cancel_right]
    · have hLower : 1 ≤ t := le_of_not_ge h
      have hUpper : t < 2 := ht.2
      have hBound : t - 1 ∈ Set.Icc 0 2 := ⟨by linarith, by linarith⟩
      rw [← coe_parent_sub_half z, onCover v u (t - 1) hBound,
        doubleParent_low H v u (t - 1) (by linarith), doubleParent_high H hp u v t hLower,
        relabelFlag_mul, parentPermutation_mul_self]
      rfl

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
