import SantaClaus.Applications.MinGroups
import SantaClaus.Applications.ScheduleGap
import SantaClaus.Applications.SteinerGap

/-! Both grouped constructions preserve the original gap and the empty
word certifying that the source was already known to be negative. -/
noncomputable section
namespace SantaClaus.MinGroup

-- uses: MinGroup.group makespanGap
theorem schedules : ∃ c : ℝ, 0 < c ∧ Builder 3 (Schedules c) := by
  obtain ⟨c,C,M,hc,_,hm⟩ := makespanGap
  refine ⟨c,hc,MinGroup.group (M := M) (C := C) ?_⟩
  intro x hv hd hh
  obtain ⟨s,A,D,hs,ha,run⟩ := hm x hv hd hh
  exact ⟨_,run,Or.inr ⟨by simp [pack,frame],s,A,D,rfl,hs,ha⟩⟩

-- uses: MinGroup.group steinerGap
theorem networks : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Builder 2 (Networks c C) := by
  obtain ⟨c,C,M,hc,hC,hm⟩ := steinerGap
  refine ⟨c,C,hc,hC,MinGroup.group (M := M) (C := C) ?_⟩
  intro x hv hd hh
  rcases hm x hv hd hh with ⟨no,run⟩ | ⟨g,J,r,Λ,hg,run⟩
  · exact ⟨_,run,Or.inl ⟨rfl,no⟩⟩
  · exact ⟨_,run,Or.inr ⟨by simp [pack,frame],g,J,r,Λ,rfl,hg⟩⟩

end SantaClaus.MinGroup
