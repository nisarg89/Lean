import BalancedFairDivision.Addendum.FourAgentTorusFamilyModel

/-! The compact fundamental interval covers the parent circle. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.FourAgentTorusFamilyModel

open FourAgentTorusAssembly

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

abbrev ParentCover := FourAgentRankModel.Circle × FourAgentRankModel.Circle × Set.Icc (0 : ℝ) 2

noncomputable def parentCoordinate (x : AddCircle (2 : ℝ)) : ℝ :=
  (AddCircle.equivIco (2 : ℝ) 0 x).val

theorem parentCoordinate_mem (x : AddCircle (2 : ℝ)) : parentCoordinate x ∈ Set.Ico 0 2 := by
  simpa only [parentCoordinate, zero_add] using (AddCircle.equivIco (2 : ℝ) 0 x).property

@[simp] theorem coe_parentCoordinate (x : AddCircle (2 : ℝ)) :
    (parentCoordinate x : AddCircle (2 : ℝ)) = x :=
  AddCircle.coe_equivIco

theorem parentCoordinate_coe {t : ℝ} (ht : t ∈ Set.Ico 0 2) :
    parentCoordinate (t : AddCircle (2 : ℝ)) = t := by
  apply AddCircle.equivIco_coe_of_mem
  simpa only [zero_add] using ht

def parentCover (x : ParentCover) : ThreeTorus := (x.1, x.2.1, x.2.2.val)

theorem parentCover_quotient : Topology.IsQuotientMap parentCover := by
  have hThird : Continuous (fun x : ParentCover => (x.2.2.val : AddCircle (2 : ℝ))) :=
    continuous_quot_mk.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hCont : Continuous parentCover := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).prodMk hThird)
  apply hCont.isClosedMap.isQuotientMap hCont
  rintro ⟨u, v, x⟩
  have h := parentCoordinate_mem x
  exact ⟨(u, v, ⟨parentCoordinate x, h.1, h.2.le⟩),
    congrArg (fun t : AddCircle (2 : ℝ) => (u, v, t)) (coe_parentCoordinate x)⟩

end FairDivision.BF.Addendum.FourAgentTorusFamilyModel
