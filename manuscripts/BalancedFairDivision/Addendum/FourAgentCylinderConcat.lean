import BalancedFairDivision.Addendum.FourAgentTorusFamilyModel
import Mathlib.Topology.Piecewise

/-! Concatenation along the parent coordinate preserves both child laws. -/

set_option autoImplicit false
noncomputable section

namespace FairDivision.BF.Addendum.FourAgentCylinderConcat

open FairDivision.Finite.ProjectionRanking.Model FairDivision.Finite.ProjectionRanking.WeightModel FourAgentTorusAssembly FourAgentTorusFamilyModel

private def firstHalf (t : unitInterval) : unitInterval :=
  ⟨min 1 (2 * t.val), le_min zero_le_one (mul_nonneg (by norm_num) t.2.1), min_le_left _ _⟩

private def secondHalf (t : unitInterval) : unitInterval :=
  ⟨max 0 (2 * t.val - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩

private theorem continuous_firstHalf : Continuous firstHalf :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _

private theorem continuous_secondHalf : Continuous secondHalf :=
  (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

theorem append_parent_cylinders {m : ℕ}
    (F G : C(ParentCylinder, AllocationFlagRealization m))
    (hF : ChildEquivariant F) (hG : ChildEquivariant G)
    (agree : ∀ u v, F (u,v,endTime) = G (u,v,startTime)) :
    ∃ H : C(ParentCylinder, AllocationFlagRealization m), ChildEquivariant H ∧
      (∀ u v, H (u,v,startTime) = F (u,v,startTime)) ∧
      (∀ u v, H (u,v,endTime) = G (u,v,endTime)) := by
  let cut : Set ParentCylinder := {x | x.2.2.val ≤ (1/2 : ℝ)}
  let left (x : ParentCylinder) := F (x.1,x.2.1,firstHalf x.2.2)
  let right (x : ParentCylinder) := G (x.1,x.2.1,secondHalf x.2.2)
  have cTime : Continuous (fun x : ParentCylinder => x.2.2) := continuous_snd.comp continuous_snd
  have cOther : Continuous (fun x : ParentCylinder => x.2.1) := continuous_fst.comp continuous_snd
  have cLeft : Continuous left :=
    F.continuous.comp (continuous_fst.prodMk (cOther.prodMk (continuous_firstHalf.comp cTime)))
  have cRight : Continuous right :=
    G.continuous.comp (continuous_fst.prodMk (cOther.prodMk (continuous_secondHalf.comp cTime)))
  have boundary (x : ParentCylinder) (hx : x ∈ frontier cut) : left x = right x := by
    have frontier_subset :
        frontier cut ⊆ {x : ParentCylinder | x.2.2.val = (1/2 : ℝ)} :=
      frontier_le_subset_eq (continuous_subtype_val.comp cTime) continuous_const
    have atMiddle : x.2.2.val = (1/2 : ℝ) := frontier_subset hx
    have timeL : firstHalf x.2.2 = endTime := Subtype.ext (by norm_num [firstHalf, endTime, atMiddle])
    have timeR : secondHalf x.2.2 = startTime :=
      Subtype.ext (by norm_num [secondHalf, startTime, atMiddle])
    unfold left right
    rw [timeL, timeR, agree]
  let H : C(ParentCylinder, AllocationFlagRealization m) :=
    ⟨cut.piecewise left right, cLeft.piecewise boundary cRight⟩
  have selectedLeft (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : unitInterval)
      (earlier : t.val ≤ (1/2 : ℝ)) : H (u,v,t) = F (u,v,firstHalf t) :=
    Set.piecewise_eq_of_mem cut left right earlier
  have selectedRight (u v : FairDivision.Finite.ProjectionRanking.Model.Circle) (t : unitInterval)
      (later : ¬t.val ≤ (1/2 : ℝ)) : H (u,v,t) = G (u,v,secondHalf t) :=
    Set.piecewise_eq_of_notMem cut left right later
  refine ⟨H,⟨?_,?_⟩,?_,?_⟩
  · intro u v t
    by_cases earlier : t.val ≤ (1/2 : ℝ)
    · rw [selectedLeft _ _ _ earlier, selectedLeft _ _ _ earlier]
      exact hF.1 u v (firstHalf t)
    · rw [selectedRight _ _ _ earlier, selectedRight _ _ _ earlier]
      exact hG.1 u v (secondHalf t)
  · intro u v t
    by_cases earlier : t.val ≤ (1/2 : ℝ)
    · rw [selectedLeft _ _ _ earlier, selectedLeft _ _ _ earlier]
      exact hF.2 u v (firstHalf t)
    · rw [selectedRight _ _ _ earlier, selectedRight _ _ _ earlier]
      exact hG.2 u v (secondHalf t)
  · intro u v
    rw [selectedLeft _ _ _ (by norm_num [startTime])]
    have start : firstHalf startTime = startTime := Subtype.ext (by norm_num [firstHalf,startTime])
    rw [start]
  · intro u v
    rw [selectedRight _ _ _ (by norm_num [endTime])]
    have finish : secondHalf endTime = endTime := Subtype.ext (by norm_num [secondHalf,endTime])
    rw [finish]


end FairDivision.BF.Addendum.FourAgentCylinderConcat
