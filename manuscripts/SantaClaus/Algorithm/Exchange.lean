import SantaClaus.Algorithm.ExchangeRoutine
import SantaClaus.Algorithm.ExchangeDeadline
import Algorithms.SC.FP
import SantaClaus.Algorithm.Trail
import FairDivision.SC.Slots

/-! Deterministic bounded-depth exchanges in Algorithm 1. -/
noncomputable section
namespace SantaClaus

/-- Includes the tree LP, path decomposition, estimator, cycle rounding and deletion. -/
-- uses:
theorem exchange :
    ∃ (M : Machine) (C d : ℕ), ∀ s : ExchangeInput,
      (¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none) →
      ∃ w, Runs M (exchangeBits s) w
        ((C : ℝ) * (s.I.n : ℝ)^(C * s.h) * (bits s.I + 1 : ℝ)^d) ∧
        (1 ≤ opt s.I → exchangeSpec s w) := by
  let good (s : ExchangeInput) :=
    ¬ ∃ p, initialSC s p ∧ ∀ t ∈ p, bigTrail s t.1 t.2 none
  let goal (s : ExchangeInput) (w : Word) := 1 ≤ opt s.I → exchangeSpec s w
  refine exchange_continuation good goal ?_
  let domain := {s : ExchangeInput // ExchangeTree.RouteWords.Valid s}
  have hs : ExchangeTree.Writer.Source (fun s : domain => exchangeExpanded s.1) Subtype.val :=
    ExchangeTree.Writer.W.self _
  obtain ⟨w,⟨f,hf,he⟩,hw⟩ := RoundCode.routine hs (fun s => s.2)
  refine poly_of_fp hf ?_
  intro s ho
  let z : domain := ⟨s.1,ho,s.2⟩
  change exchangeSpec z.1 (f (exchangeExpanded z.1))
  rw [he z]
  exact hw z

end SantaClaus
