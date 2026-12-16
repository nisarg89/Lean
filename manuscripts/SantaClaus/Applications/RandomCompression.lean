import SantaClaus.Applications.CompressionResult
import SantaClaus.Applications.RandomTest
import SantaClaus.Hardness.Grouping

/-! One-sided compression and witness recovery. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

/-- Witness recovery is checked on the original unbounded-width input. -/
-- endpoint
-- uses: Compression.randomizedCompressionOfRounding
theorem randomizedCompression (ε : ℝ) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hr₄ : PowerRounding (ε / (4 + ε))) (hr₆ : PowerRounding (ε / (6 + ε)))
    (α : ℕ → ℝ) (hα : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → α n ≤ (2 : ℝ) ^ (C * lg n ^ (1 - ε)))
    (h : Approx .agents α ∨ RandomApprox .agents α) :
    ∃ (M : RandomMachine) (C d : ℕ), ∀ s : Source, s.lists →
      HaltsBy M s.bits (((s.bits.length + 1 : ℝ)^d) *
        (2 : ℝ) ^ (C * (1 + s.x ^ ((s.a : ℝ) / (s.a + ε))))) ∧
      OneSidedSC M s.bits s.yes := by
  exact Compression.randomizedCompressionOfRounding ε hε h1 hr₄ hr₆ α hα h

end SantaClaus
