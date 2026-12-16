import SantaClaus.Hardness.AccuracyTrials
import SantaClaus.Hardness.Effective

/-! Uniform approximation schemes and parameterized source algorithms. -/
noncomputable section
namespace SantaClaus
open Filter

-- endpoint
-- uses: Trial.from_accuracy Trial.builder scoreVerifier
theorem dependenceOnAccuracy (u v : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ)
    (hc : Computable c) (h : AccuracyScheme u v c g p)
    (hp : Tendsto (fun b : ℕ => p b / (b : ℝ) ^ (1/6 : ℝ)) atTop (nhds 0)) :
    CliqueFast ∧ GridFast := by
  obtain ⟨B⟩ := Trial.builder
  exact Trial.from_accuracy B hc h hp scoreVerifier

end SantaClaus
