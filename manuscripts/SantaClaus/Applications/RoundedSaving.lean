import SantaClaus.Applications.RandomSATProgram
import SantaClaus.Hardness.SATTimeBounds
import SantaClaus.Hardness.ListRates
import SantaClaus.Hardness.ScoreVerifier
import SantaClaus.Hardness.SparseRandom

/-! One-sided SAT savings under the same effective power convention as the
deterministic table, including the variable-count transfer. -/
noncomputable section
namespace SantaClaus

-- uses: RandomSATProgram.decide ListRates.builder SATPower.growth SATPower.packet scoreVerifier SATTimeBounds.fraction Sparse.randomTransfer
theorem randomizedPowerSaving_of_rounding (α : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hr : PowerRounding (3 / (3 + ε))) (hα : PowerFactor α ε) (h : RandomApprox .agents α) :
    RandomSATTime (fun n => (2 : ℝ) ^ ((n : ℝ) ^ (3 / (3 + ε)))) ∧
    ∃ (M : RandomMachine) (C d : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
        let s := SATInput.cnf v cs
        HaltsBy M (satBits s) ((2 : ℝ) ^ (C * (v : ℝ)^ρ) * ((satBits s).length + 1 : ℝ)^d) ∧
        OneSidedSC M (satBits s) (satYes s) := by
  obtain ⟨G⟩ := ListRates.builder 0
  have hs : ∀ s : SATInput, (Source.sat s).bounded 0 := by
    intro s
    simp [Source.bounded, Source.magnitudes]
  have ht := RandomSATProgram.decide (SATPower.growth hε h1)
    (SATPower.packet G hs hε h1 hr h.1 hα .agents) scoreVerifier h
  obtain ⟨hp,hl⟩ := SATTimeBounds.fraction hε
  exact ⟨ht,Sparse.randomTransfer _ hp hl ht⟩

end SantaClaus
