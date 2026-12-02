import FairDivision.Cake.Algorithms.QueryCap
import RandomizedProportionalCake.Model

/-! Transfer the capped-prefix bound to the paper’s linear-query statement. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Fallback

open FairDivision.Cake

open FairDivision.Cake FairDivision.Cake.Fallback MeasureTheory
open scoped ENNReal

/-- Transfer the capped-prefix estimate to the whole linear-query protocol. -/
theorem linearUpperOfAttempts (kind : Kind) (A B : ℕ)
    (attempt : ∀ n : ℕ, 0 < n → ∃ (p : Protocol n) (gap : ℕ),
      PrefixReady p kind gap (B * n) ∧
      ∀ profile policy, policy.Legal profile →
        (∫⁻ seed, (prefixCost p profile policy gap seed : ℝ≥0∞) ∂seedLaw) ≤ (A * n : ℕ)) :
    LinearUpper kind := by
  refine ⟨max 1 (3 * A), max B 1, by omega, by omega, fun n hn => ?_⟩
  obtain ⟨p, gap, ready, hmean⟩ := attempt n hn
  obtain ⟨f, hf⟩ := evenPaz_spec (n := n) hn kind
  obtain ⟨wrapper, hWrapper⟩ := capWrapper hn ready hf
  refine ⟨wrapper, ?_, ?_⟩
  · intro profile policy hlegal
    obtain ⟨hLegal, hSeeds⟩ := hWrapper profile policy hlegal
    refine ⟨hLegal, fun seed => ?_⟩
    obtain ⟨t, _, _, h, D, q, s, hret, _, hComp, hProp, hInt, _, _, _⟩ := hSeeds seed
    refine ⟨t + s, h, D, q, hret, hComp, hProp, hInt.trans ?_⟩
    exact max_le (Nat.mul_le_mul_right n (le_max_left B 1))
      (by simpa using Nat.mul_le_mul_right n (le_max_right B 1))
  · intro profile policy hlegal
    have hpoint (seed : Seed) : wrapper.queryCost profile policy seed ≤
        (3 * prefixCost p profile policy gap seed : ℕ) := by
      obtain ⟨_, _, _, _, _, q, _, _, hQ, _, _, _, hR, _, _⟩ := (hWrapper profile policy hlegal).2 seed
      rw [hQ]
      exact_mod_cast hR
    have he := expectedQueries_of_prefix wrapper profile policy (prefixCost p profile policy gap) A
      (prefixCost_measurable p profile policy gap) hpoint (hmean profile policy hlegal)
    exact he.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right n (le_max_right 1 (3 * A))))

end RandomizedProportionalCake.Fallback
