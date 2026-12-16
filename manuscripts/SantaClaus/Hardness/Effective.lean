import SantaClaus.Hardness.Grouping
import SantaClaus.Hardness.ScoreVerifier
import SantaClaus.Hardness.CliqueTrial

/-! Parameterized consequences for a computable cutoff or bounded degree. -/
noncomputable section
namespace SantaClaus

theorem Trial.builder : Nonempty Trial.Builder := by
  obtain ⟨M,C₀,C,h₀,h₁,run⟩ := groupingEquality
  exact ⟨⟨M,C₀,C,h₀,h₁,fun s hs t ht hk => (run s hs t ht hk).1⟩⟩

-- uses: Trial.from_effective Trial.builder scoreVerifier
theorem effectiveClique (u : SizeMode) (α : ℕ → ℝ) :
    Effective α → Approx u α → CliqueFPT := by
  obtain ⟨B⟩ := Trial.builder
  exact fun he ha => Trial.from_effective B he ha scoreVerifier

-- endpoint
-- uses: effectiveClique cliqueCollapse
theorem parameterizedHardness (u : SizeMode) (α : ℕ → ℝ) :
    Effective α → Approx u α → Collapse := by
  exact fun he ha => cliqueCollapse (effectiveClique u α he ha)

-- endpoint
-- uses: Trial.from_uniform Trial.builder scoreVerifier
theorem boundedDegree (u v : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ)
    (hc : Computable c) (hg : Computable g) (h : AccuracyScheme u v c g p)
    (hp : ∃ D, ∀ b : ℕ, 0 < b → p b ≤ D) : Collapse := by
  obtain ⟨B⟩ := Trial.builder
  exact Trial.from_uniform B hc hg h hp scoreVerifier

end SantaClaus
