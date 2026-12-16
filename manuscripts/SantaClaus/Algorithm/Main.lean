import SantaClaus.Algorithm.MixedRound
import SantaClaus.Algorithm.Uniform
import SantaClaus.Algorithm.Exchange

/-! Theorem 1. One parameter and two specializations, with absolute constants. -/
noncomputable section
namespace SantaClaus

-- endpoint
-- uses: exchange roundUnitRows
theorem uniformApproximation :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ (I : Inst) (b : ℕ), 1 ≤ b →
      approxRun M I (request I b)
        ((C : ℝ) * ((I.n : ℝ) ^ (1 / (b : ℝ)) + lg I.n ^ 3))
        ((C : ℝ) * (I.n : ℝ)^(C * b) * (bits I + 1 : ℝ)^d) := by
  exact Uniform.uniform BatchWords.mixed

-- endpoint
-- uses: uniformApproximation
theorem fixedAccuracyApproximation :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ I : Inst,
      approxRun M I (request I ⌈1 / ε⌉₊)
        ((C : ℝ) * (1 / ε)^3 * (I.n : ℝ)^ε)
        ((C : ℝ) * (I.n : ℝ)^((C : ℝ) / ε) * (bits I + 1 : ℝ)^d) := by
  exact fixed_of_uniform uniformApproximation

/-- Pad logarithms at small n. The machine chooses its own depth. -/
-- endpoint
-- uses: uniformApproximation
theorem quasiApproximation :
    ∃ (M : Machine) (C d : ℕ), 0 < C ∧ ∀ I : Inst,
      approxRun M I (encode I) ((C : ℝ) * lg (2 * I.n)^3)
        ((C : ℝ) * (I.n : ℝ) ^ ((C : ℝ) * lg (2 * I.n) / max 1 (lg (lg (2 * I.n)))) *
          (bits I + 1 : ℝ)^d) := by
  exact quasi_of_uniform uniformApproximation

end SantaClaus
