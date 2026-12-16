import SantaClaus.Applications.ScheduleGap
import SantaClaus.Applications.MakespanBounds
import Algorithms.SC.Scheduling
import SantaClaus.Applications.MinBuilders
import SantaClaus.Applications.MinTests
import SantaClaus.Applications.MinSAT

/-! Binary gate replacement followed by the two-time scheduling reduction. -/
noncomputable section
namespace SantaClaus

-- uses: MinGroup.schedules MinGroup.schedules_ready MinGroup.scheduleSolve MinGroup.clique MinGroup.scheduleReserve MinGroup.sat MinGroup.scheduleFits MinGroup.scheduleRate
theorem makespanReductions (ε : ℝ) (h : 0 < ε) (h' : ε < 1)
    (alg : SchedApprox twoTimes (2 - ε)) :
    CliqueFPT ∧ SATExp (fun n => (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hε : ε ∈ Set.Ioo (0:ℝ) 1 := ⟨h,h'⟩
  obtain ⟨c,hc,builder⟩ := MinGroup.schedules
  obtain ⟨B,hB,slack⟩ := MinGroup.schedules_ready hc hε.1
  have solver := MinGroup.scheduleSolve h alg builder slack
  exact ⟨MinGroup.clique (by decide : 3 ≤ 3) (MinGroup.scheduleReserve B) solver,
    MinGroup.sat (by decide : 1 ≤ 3) hB MinGroup.scheduleRate (MinGroup.scheduleFits B) solver⟩

-- endpoint
-- uses: makespanReductions cliqueCollapse
theorem makespanRestricted (ε : ℝ) (h : 0 < ε) (h' : ε < 1)
    (alg : SchedApprox twoTimes (2 - ε)) :
    Collapse ∧ SATExp (fun n => (n : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨fpt,sat⟩ := makespanReductions ε h h' alg
  exact ⟨cliqueCollapse fpt,sat⟩

-- endpoint
-- uses: makespanRestricted
theorem makespanGeneral (ε : ℝ) (h : 0 < ε) (h' : ε < 1)
    (alg : SchedApprox (fun _ => True) (2 - ε)) :
    Collapse ∧ SATExp (fun n => (n : ℝ) ^ (3 / 4 : ℝ)) := by
  apply makespanRestricted ε h h'
  obtain ⟨M,C,d,run⟩ := alg
  exact ⟨M,C,d,fun x => run ⟨x.val,trivial⟩⟩

end SantaClaus
