import SantaClaus.Applications.Makespan
import SantaClaus.Applications.Steiner
import SantaClaus.Applications.MinRandomTests
import SantaClaus.Applications.MinRandomTime
import Algorithms.SC.Scheduling
import Algorithms.SC.Steiner

/-! Randomized reductions for minimization problems with efficiently checkable outputs. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

-- endpoint
-- uses: MinGroup.schedules MinGroup.schedules_ready MinGroup.scheduleTrials ScheduleCheck.test_fp ScheduleCheck.test_exact MinGroup.randomClique MinGroup.randomSAT MinGroup.scheduleReserve MinGroup.scheduleRate MinGroup.scheduleFits
theorem randomizedMakespan (ε : ℝ) (h : 0 < ε) (h' : ε < 1)
    (alg : RandomMin Schedule schedBits schedOut twoTimes eligible
      (fun x s => (makespan x s : ℝ)) (fun _ => 2 - ε)) :
    RandomCliqueFPT ∧ RandomSATTime (fun n => (2 : ℝ) ^ ((n : ℝ) ^ (3/4 : ℝ))) := by
  obtain ⟨c,hc,builder⟩ := MinGroup.schedules
  obtain ⟨B,hB,slack⟩ := MinGroup.schedules_ready hc h
  have trials := MinGroup.scheduleTrials h h' alg builder slack
    ScheduleCheck.test_fp ScheduleCheck.test_exact
  exact ⟨MinGroup.randomClique (by decide : 3 ≤ 3) (MinGroup.scheduleReserve B) trials,
    MinGroup.randomSAT (by decide : 1 ≤ 3) hB MinGroup.scheduleRate (MinGroup.scheduleFits B) trials⟩

-- endpoint
-- uses: MinGroup.networks MinGroup.effective_ready MinGroup.satLog_ready MinGroup.networkTrials SteinerCheck.test_fp SteinerCheck.test_exact MinGroup.randomClique MinGroup.randomSAT MinGroup.graphReserve MinGroup.networkRate MinGroup.logFits
theorem randomizedSteiner (u : DSTSize) (α : ℕ → ℝ) (alg : RandomDST u α) :
    (Effective α → RandomCliqueFPT) ∧
    (Polylog α → RandomSATTime (fun n =>
      (2 : ℝ) ^ ((n : ℝ) ^ (2 / 3 : ℝ) * lg n ^ (1 / 3 : ℝ)))) := by
  obtain ⟨c,C,hc,hC,builder⟩ := MinGroup.networks
  constructor
  · intro h
    obtain ⟨F,hF,slack⟩ := MinGroup.effective_ready hc hC h
    have trials := MinGroup.networkTrials h.1 alg builder slack
      SteinerCheck.test_fp SteinerCheck.test_exact
    exact MinGroup.randomClique (by decide : 2 ≤ 3) (MinGroup.graphReserve hF) trials
  · intro h
    obtain ⟨B,hB,slack⟩ := MinGroup.satLog_ready hc hC h
    have trials := MinGroup.networkTrials h.1 alg builder slack
      SteinerCheck.test_fp SteinerCheck.test_exact
    exact MinGroup.randomSAT (by decide : 1 ≤ 2) hB MinGroup.networkRate (MinGroup.logFits B) trials

end SantaClaus
