import SantaClaus.Applications.RandomSetup
import SantaClaus.Hardness.Effective

/-! Randomized approximation and the dependence on accuracy. -/
noncomputable section
namespace SantaClaus
open scoped ENNReal

-- endpoint
-- uses: Trial.builder Trial.graph_read scoreVerifier schemeRace randomRate
theorem randomizedAccuracy (u : SizeMode) (c g : ℕ → ℕ) (p : ℕ → ℝ)
    (hc : Computable c) (hp : Filter.Tendsto (fun b : ℕ => p b / (b : ℝ) ^ (1 / 6 : ℝ))
      Filter.atTop (nhds 0))
    (hpos : ∀ b, 0 < b → 0 < c b ∧ 0 < g b ∧ 0 ≤ p b)
    (h : ∃ (M : RandomMachine) (δ : ℝ) (d : ℕ), ∀ I, Restricted I → ∀ b, 0 < b →
      RandomScore M (request I b) I (c b * (sizeOfSC u I : ℝ) ^ (1 / (b : ℝ))) δ ∧
      MeanTime M (request I b) ≤ ENNReal.ofReal
        (g b * (sizeOfSC u I : ℝ) ^ p b * (bits I + 1 : ℝ)^d)) :
    ∃ (M : RandomMachine) (φ : ℕ → ℝ) (C : ℕ),
      Filter.Tendsto (fun k : ℕ => φ k / k) Filter.atTop (nhds 0) ∧
      ∀ G : CliqueInput, 2 ≤ G.k → G.k ≤ G.V →
        MeanTime M (cliqueBits G) ≤ ENNReal.ofReal (C * (G.V : ℝ) ^ φ G.k) ∧
        OneSidedSC M (cliqueBits G) (IsCliqueYes G) := by
  obtain ⟨M,δ,d,hM⟩ := h
  let F : RandomScheme u c g p := ⟨M,δ,d,hpos,hM⟩
  obtain ⟨B⟩ := Trial.builder
  obtain ⟨R⟩ := Trial.graph_read
  obtain ⟨σ,hr⟩ := schemeRace F B R hc scoreVerifier
  exact randomRate B c g σ p hp (fun b hb => (hpos b hb).2.2) hr

end SantaClaus
