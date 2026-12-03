import CutEvalTradeoff.Lower.Approximate
import CutEvalTradeoff.DeterministicReplay

/-! Separate the cut and evaluation budgets on the same hard run. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff

open FairDivision.Cake

namespace Lower

theorem query_counts_add {Agent : Type*} (h : RobertsonWebb.History Agent) :
    h.cutCount + h.evalCount = h.length :=
  RobertsonWebb.History.cutCount_add_evalCount h

theorem eval_lower_of_total_lower {n : ℕ} (c : ℝ)
    (h : DetHistory n) (ht : c * nLogN n ≤ (h.length : ℝ))
    (hc : (RobertsonWebb.History.cutCount h : ℝ) ≤ (c / 2) * nLogN n) :
    (c / 2) * nLogN n ≤ (RobertsonWebb.History.evalCount h : ℝ) := by
  have hLength : (h.cutCount : ℝ) + (h.evalCount : ℝ) = h.length := by
    exact_mod_cast query_counts_add h
  linarith only [hLength, ht, hc]

end Lower

theorem approximate_lower (kind : Kind) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ApproximateLower kind ε := by
  obtain ⟨c, hc, N₁, hN₁, hTotal⟩ := approximate_total_query_lower kind ε hε hε'
  refine ⟨c / 2, by positivity, ?_⟩
  intro family hSolves hCuts
  obtain ⟨N₂, hCut⟩ := hCuts (c / 2) (by positivity)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro n hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨profile, policy, h, D, hLegal, hReturns, hCost⟩ :=
    hTotal n hn₁ (family n) (hSolves n (hN₁.trans hn₁))
  exact ⟨profile, policy, h, D, hLegal, hReturns,
    Lower.eval_lower_of_total_lower c h hCost (hCut n hn₂ profile policy hLegal h hReturns.1)⟩

end CutEvalTradeoff
