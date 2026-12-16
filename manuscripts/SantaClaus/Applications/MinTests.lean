import SantaClaus.Applications.MinDecision
import SantaClaus.Applications.MinMargins
import SantaClaus.Applications.ScheduleCheck
import SantaClaus.Applications.SteinerCheck

/-! Polynomial-time approximation answers decide the grouped instance
whenever the analytic factor comparison has the required slack. -/
noncomputable section
namespace SantaClaus.MinGroup

variable {c C ε : ℝ} {α : ℕ → ℝ} {u : DSTSize} {good : Source → ℕ → ℕ → Prop}

-- uses: MinGroup.solve ScheduleCheck.test_fp ScheduleCheck.test_exact scheduleApproxOutput
theorem scheduleSolve (he : 0 < ε) (alg : SchedApprox twoTimes (2-ε))
    (builder : Builder 3 (Schedules c)) (slack : ScheduleSlack c ε good) :
    Solves 3 good := by
  obtain ⟨M,Q,k,run⟩ := scheduleApproxOutput he alg
  apply solve builder ScheduleCheck.test_fp
  refine ⟨M,Q,k,?_⟩
  rintro ⟨j,ne⟩
  rcases j.result with ⟨empty,_⟩ | ⟨x,hv,hH,_,hw,yes,_,s,A,D,out,gap,hA⟩
  · exact (ne empty).elim
  have threshold := slack j.s j.t j.H j.valid j.margin x hv hH hw A hA
  obtain ⟨a,_,time,correct⟩ := run x s A D gap threshold
  have pos : 0 < (A:ℝ) := lt_of_lt_of_le (by positivity) hA
  refine ⟨schedOut s a,?_,?_⟩
  · change Runs M (fieldAt j.w 0) _ ((Q:ℝ)*((fieldAt j.w 0).length+1:ℝ)^k)
    rw [out,fieldAt_pack _ 0 (by simp)]
    exact time
  · change ScheduleCheck.test (frame j.w ++ schedOut s a) ↔ j.s.yes
    rw [out]
    exact (ScheduleCheck.test_exact s a A gap.1 (by exact_mod_cast pos)).trans (correct.trans yes)

-- uses: MinGroup.solve SteinerCheck.test_fp SteinerCheck.test_exact steinerApproxOutput
theorem networkSolve (hα : Factor α) (alg : DSTApprox u α)
    (builder : Builder 2 (Networks c C)) (slack : NetworkSlack c C α good) :
    Solves 2 good := by
  obtain ⟨M,Q,k,run⟩ := steinerApproxOutput hα alg
  apply solve builder SteinerCheck.test_fp
  refine ⟨M,Q,k,?_⟩
  rintro ⟨j,ne⟩
  rcases j.result with ⟨empty,_⟩ | ⟨x,hv,hH,_,hw,yes,_,g,J,r,Λ,out,gap⟩
  · exact (ne empty).elim
  have threshold := slack j.s j.t j.H j.valid j.margin x hv hH hw g J r Λ gap u
  obtain ⟨a,_,time,correct⟩ := run x g J r Λ c C gap threshold
  refine ⟨arcBits g a,?_,?_⟩
  · change Runs M (fieldAt j.w 0) _ ((Q:ℝ)*((fieldAt j.w 0).length+1:ℝ)^k)
    rw [out,fieldAt_pack _ 0 (by simp)]
    exact time
  · change SteinerCheck.test (frame j.w ++ arcBits g a) ↔ j.s.yes
    rw [out]
    exact (SteinerCheck.test_exact g a J r Λ gap.1).trans (correct.trans yes)

end SantaClaus.MinGroup
