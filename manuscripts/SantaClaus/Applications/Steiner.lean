import SantaClaus.Applications.SteinerGap
import SantaClaus.Gap.SteinerBudget
import Algorithms.SC.Steiner
import SantaClaus.Applications.MinBuilders
import SantaClaus.Applications.MinTests
import SantaClaus.Applications.MinSAT

/-! Terminal counting with shorter codes, subdivision, and both measures of size. -/
noncomputable section
namespace SantaClaus

-- uses: MinGroup.networks MinGroup.networkSolve MinGroup.effective_ready MinGroup.graphReserve MinGroup.clique
theorem steinerClique (u : DSTSize) (α : ℕ → ℝ) (h : Effective α)
    (alg : DSTApprox u α) : CliqueFPT := by
  obtain ⟨c,C,hc,hC,builder⟩ := MinGroup.networks
  obtain ⟨F,hF,slack⟩ := MinGroup.effective_ready hc hC h
  exact MinGroup.clique (by decide : 2 ≤ 3) (MinGroup.graphReserve hF)
    (MinGroup.networkSolve h.1 alg builder slack)

-- endpoint
-- uses: steinerClique cliqueCollapse
theorem steinerEffective (u : DSTSize) (α : ℕ → ℝ) (h : Effective α)
    (alg : DSTApprox u α) : Collapse := cliqueCollapse (steinerClique u α h alg)

-- endpoint
-- uses: MinGroup.networks MinGroup.satLog_ready MinGroup.networkSolve MinGroup.sat MinGroup.networkRate MinGroup.logFits
theorem steinerPolylog (u : DSTSize) (α : ℕ → ℝ) (h : Polylog α)
    (alg : DSTApprox u α) :
    SATExp (fun n => (n : ℝ) ^ (2 / 3 : ℝ) * lg n ^ (1 / 3 : ℝ)) := by
  obtain ⟨c,C,hc,hC,builder⟩ := MinGroup.networks
  obtain ⟨B,hB,slack⟩ := MinGroup.satLog_ready hc hC h
  exact MinGroup.sat (by decide : 1 ≤ 2) hB MinGroup.networkRate (MinGroup.logFits B)
    (MinGroup.networkSolve h.1 alg builder slack)

end SantaClaus
