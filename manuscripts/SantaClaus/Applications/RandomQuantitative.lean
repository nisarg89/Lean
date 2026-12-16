import SantaClaus.Applications.RoundedSaving
import SantaClaus.Applications.RandomFirstCrossing
import SantaClaus.Applications.Randomized
import SantaClaus.Applications.RandomApplications
import SantaClaus.Hardness.Quantitative

/-! Randomized SAT decision keeps the first-crossing rate and one-sided error. -/
noncomputable section
namespace SantaClaus

-- endpoint
-- uses: randomizedPowerSaving_of_rounding
theorem randomizedPowerSaving (α : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hr : PowerRounding (3 / (3 + ε))) (hα : PowerFactor α ε) (h : RandomApprox .agents α) :
    RandomSATTime (fun n => (2 : ℝ) ^ ((n : ℝ) ^ (3 / (3 + ε)))) ∧
    ∃ (M : RandomMachine) (C d : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
        let s := SATInput.cnf v cs
        HaltsBy M (satBits s) ((2 : ℝ) ^ (C * (v : ℝ)^ρ) * ((satBits s).length + 1 : ℝ)^d) ∧
        OneSidedSC M (satBits s) (satYes s) := by
  exact randomizedPowerSaving_of_rounding α ε hε h1 hr hα h

end SantaClaus
