import RandomizedProportionalCake.Lower.DeterministicHardRun

/-! Deterministic Robertson–Webb lower bounds with unrestricted output endpoints. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake

open FairDivision.Cake

open DeterministicHardRun OutputCompression TranscriptExtension
open scoped ENNReal

private theorem deterministic_queries_lower_bound (kind : Kind) (rho : ℝ)
    (hpos : 0 < rho) (hle : rho ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ p : Protocol n,
        SolvesDeterministic p kind rho →
        ∃ profile policy, policy.Legal profile ∧
          ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤
            p.queryCost profile policy deterministicSeed := by
  obtain ⟨C, hC, start, hstart, htree⟩ := exists_valueTree_budget_trace kind rho hpos hle
  obtain ⟨c, hc, growth, hgrowth₀, hgrowth⟩ := hardTreeDepth_log_growth C hC
  refine ⟨c, hc, max start growth, ?_, ?_⟩
  · have h := hstart.trans (le_max_left start growth)
    omega
  intro n hn p hp
  have hns : start ≤ n := (le_max_left _ _).trans hn
  have hng : growth ≤ n := (le_max_right _ _).trans hn
  obtain ⟨events, hFollows, hExists, hRun | ⟨D, hReturn, hObstruction⟩⟩ :=
    htree n hns p hp.1 (fun profile policy hlegal => (hp.2 profile policy hlegal).1)
  · obtain ⟨profile, hProfile⟩ := hExists
    obtain ⟨policy, hLegal, hCost⟩ := cost_ge_of_followed_trace p profile events hFollows hProfile
    refine ⟨profile, policy, hLegal, ?_⟩
    have hScale : 0 < 1000 * (C : ℝ) :=
      mul_pos (by norm_num) (by exact_mod_cast hC)
    have hBudget : (n : ℝ) * (hardTreeDepth n : ℝ) / (1000 * (C : ℝ)) ≤ events.length := by
      apply (div_le_iff₀ hScale).mpr
      exact_mod_cast (show n * hardTreeDepth n ≤ events.length * (1000 * C) by
        simpa only [mul_comm (events.length) (1000 * C)] using hRun)
    have h := ENNReal.ofReal_le_ofReal ((hgrowth n hng).trans hBudget)
    exact (by simpa only [ENNReal.ofReal_natCast] using h :
      ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤ (events.length : ℝ≥0∞)).trans hCost
  · let fallback : Agent n := ⟨0, by omega⟩
    obtain ⟨D', hComplete, hEntries, hEnds, hGoal⟩ :=
      exists_compressed_output p kind rho hp fallback events D hFollows hReturn hExists
    obtain ⟨profile, hProfile, hFail⟩ := hObstruction D' hComplete hEntries hEnds
    exact (hFail (hGoal profile hProfile)).elim

/-- The ordinary-cake lower bound allows incomplete output and any fixed positive factor. -/
theorem deterministic_cake_queries_lower_bound (rho : ℝ) (hpos : 0 < rho) (hle : rho ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ p : Protocol n,
        SolvesDeterministic p .cake rho →
        ∃ profile policy, policy.Legal profile ∧
          ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤
            p.queryCost profile policy deterministicSeed :=
  deterministic_queries_lower_bound .cake rho hpos hle

/-- The burnt-cake lower bound requires complete exactly proportional output. -/
theorem deterministic_burnt_cake_queries_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ p : Protocol n,
        SolvesDeterministic p .burntCake 1 →
        ∃ profile policy, policy.Legal profile ∧
          ENNReal.ofReal (c * (n : ℝ) * Real.log (n : ℝ)) ≤
            p.queryCost profile policy deterministicSeed :=
  deterministic_queries_lower_bound .burntCake 1 (by norm_num) le_rfl

end RandomizedProportionalCake
