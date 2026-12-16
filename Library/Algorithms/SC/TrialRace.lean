import Algorithms.SC.RaceLaw

/-! Race the randomized tests selected by a deterministic, possibly partial constructor.
Empty answers abstain. Single-bit answers are immediate decisions. Every other
conclusive answer encodes the test input, verifier input and reciprocal success bound. -/
namespace SantaClaus
noncomputable section
open Complexity
open scoped ENNReal

-- uses: trialStage_fp compileStages raceAccurate raceTimeout Runs.pos StageMachine.expected StageMachine.accurate
theorem randomizedRace (B : Machine) (M : RandomMachine) {check : Word → Bool}
    (hc : (fun w => [check w]) ∈ FP) :
    ∃ (N : RandomMachine) (C d : ℕ), ∀ (x : Word) (P : Prop) (t : ℕ) (w : Word) (T : ℝ),
      (∀ i v s, Runs B (searchInput x i) v s → v = [] ∨ ∃ U, TrialClaim M check P v U) →
      Runs B (searchInput x t) w T → TrialClaim M check P w T →
      MeanTime N x ≤ ENNReal.ofReal ((C : ℝ) * (x.length + (t : ℝ) + T + 1)^d) ∧
      (P → 2 / 3 ≤ Mass N x (· = [true])) ∧
      (¬P → Mass N x (· = [false]) = 1) := by
  obtain ⟨Q,A,d,h⟩ := compileStages (trialStage_fp B M hc false)
  refine ⟨raceMachine Q,raceScale A d,2*(d+1),?_⟩
  intro x P t w T hall ht hw
  have he := h.expected ht.pos.le (raceTimeout ht hw)
  exact ⟨he,h.accurate (raceAccurate hall) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)⟩

-- uses: trialStage_fp compileStages fixedAccurate fixedStops fixedTimeout Runs.pos StageMachine.halts StageMachine.expected StageMachine.accurate
theorem randomTrial (B : Machine) (M : RandomMachine) {check : Word → Bool}
    (hc : (fun w => [check w]) ∈ FP) :
    ∃ (N : RandomMachine) (C d : ℕ), ∀ (x : Word) (P : Prop) (w : Word) (S : ℝ) (T : ℕ),
      Runs B x (pack [w,List.replicate T true]) S → TrialClaim M check P w T →
      HaltsBy N x ((C : ℝ) * (x.length + S + 1 : ℝ)^d) ∧
      (P → 2 / 3 ≤ Mass N x (· = [true])) ∧
      (¬P → Mass N x (· = [false]) = 1) := by
  obtain ⟨Q,A,d,h⟩ := compileStages (trialStage_fp B M hc true)
  refine ⟨raceMachine Q,A*3^(d+1)+2,d+1,?_⟩
  intro x P w S T hb hw
  have hs := fixedStops hb hw
  have he := h.expected hb.pos.le (fixedTimeout hb.pos.le hs)
  exact ⟨h.halts hb.pos.le hs,h.accurate (fixedAccurate hb hw)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)⟩

end
end SantaClaus
