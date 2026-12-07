import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPairwiseSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessDualScaling
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPositiveWeights

/-!
# Near-unit spending after normalizing prices

The manuscript divides the common-improvement dual by the largest
spending. The pairwise spending estimate then makes every agent's
spending lie in `[1 - ρ, 1]`. The arithmetic parameter budget is kept
as an explicit premise so that its numerical verification is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The four numerical estimates in the manuscript imply the
budget needed for spending synchronization. -/
theorem expandedSpending_parameterBudget
    (M T e σ ρ : ℝ) (hρ : 0 ≤ ρ)
    (hstep : M * (1 / T) ≤ ρ / 100)
    (hvariation : M * T * e ≤ ρ / 1000)
    (henvy : M * e ≤ ρ / 1000)
    (hslack : σ ≤ ρ / 10000) :
    2 * M * (2 / T + 6 * T * e + 2 * e) + 8 * σ ≤ ρ := by
  have htwo : (2 : ℝ) / T = 2 * (1 / T) := by ring
  rw [htwo]
  nlinarith [hstep, hvariation, henvy, hslack]

/-- The universal-good price estimate is the weight bound
used after dividing by maximum spending. -/
theorem maxWeight_le_spendingScale
    (δ θ αmax bmax M : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ)
    (hM : M = 6 / (δ * θ))
    (hbound : δ * θ * αmax ≤ 6 * bmax) :
    αmax ≤ M * bmax := by
  rw [hM]
  have hident : (6 / (δ * θ)) * bmax =
      (6 * bmax) / (δ * θ) := by ring
  rw [hident]
  exact (le_div_iff₀ (mul_pos hδ hθ)).2 (by nlinarith [hbound])

/-- Every expanded agent spends within `ρ` of the maximum after
normalization, given the manuscript's weight, slack, and numerical
budget estimates. -/
theorem expandedAgent_normalizedSpending_bounds {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax bmax M σ ρ : ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hk : 0 < k) (hT : 0 < T)
    (i₀ : Fin n) (a₀ : Fin k)
    (hbmax : 0 < bmax)
    (hupper : ∀ i, matchingSpending p x i ≤ bmax)
    (jmax : Fin (expandedAgentCount n k T))
    (hattain : matchingSpending p x jmax = bmax)
    (hM : αmax ≤ M * bmax)
    (hσ : (∑ q : Fin (expandedAgentCount n k T), s q) ≤ σ * bmax)
    (hbudget :
      2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * σ ≤ ρ)
    (j : Fin (expandedAgentCount n k T)) :
    1 - ρ ≤ matchingSpending (fun g => p g / bmax) x j ∧
      matchingSpending (fun g => p g / bmax) x j ≤ 1 := by
  let C : ℝ := 2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e
  let S : ℝ := ∑ q : Fin (expandedAgentCount n k T), s q
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpair := expandedAgents_spendingDifferenceBound u x α ξ p s
    e αmax hsource hx hEF hsupport he hαnonneg hαmax hα
    hk hT i₀ a₀ jmax j
  have hraw : bmax - matchingSpending p x j ≤ 2 * αmax * C + 8 * S := by
    calc
      bmax - matchingSpending p x j =
          matchingSpending p x jmax - matchingSpending p x j := by
            rw [hattain]
      _ ≤ |matchingSpending p x jmax - matchingSpending p x j| := le_abs_self _
      _ ≤ 2 * αmax * C + 8 * S := by simpa only [C, S] using hpair
  have hweight := mul_le_mul_of_nonneg_right hM hC
  have hslack : 8 * S ≤ 8 * (σ * bmax) := by nlinarith [hσ]
  have hbudgetScaled := mul_le_mul_of_nonneg_right hbudget (le_of_lt hbmax)
  have hmargin : bmax - matchingSpending p x j ≤ ρ * bmax := by
    nlinarith [hraw, hweight, hslack, hbudgetScaled]
  constructor
  · rw [matchingSpending_div]
    apply (le_div_iff₀ hbmax).2
    nlinarith [hmargin]
  · rw [matchingSpending_div]
    apply (div_le_iff₀ hbmax).2
    simpa using hupper j


/-- A total-slack bound gives the manuscript's lower bound on each
normalized welfare weight once spending is near one. -/
theorem normalizedWeight_ge_of_totalSlack {A : ℕ}
    (w x : Fin A → Fin A → ℝ)
    (α ξ p s : Fin A → ℝ)
    (bmax ρ σ : ℝ) (hbmax : 0 < bmax)
    (hsupport : IsMatchingPriceSupport w x α ξ p s)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hs : ∀ i, 0 ≤ s i)
    (hS : (∑ i : Fin A, s i) ≤ σ * bmax)
    (i : Fin A)
    (hU : crossValue w x i i ≤ 1)
    (hb : 1 - ρ ≤ matchingSpending (fun g => p g / bmax) x i) :
    1 - ρ - σ ≤ α i / bmax := by
  have hsingle : s i ≤ ∑ j : Fin A, s j :=
    Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)
  have hsi : s i / bmax ≤ σ :=
    (div_le_iff₀ hbmax).2 (by linarith [hsingle, hS])
  have hscaled := matchingPriceSupport_div w x α ξ p s bmax hbmax hsupport
  exact weight_ge_of_spending_lower w x
    (fun j => α j / bmax) (fun j => ξ j / bmax)
    (fun g => p g / bmax) (fun j => s j / bmax)
    (fun j => div_nonneg (hα j) (le_of_lt hbmax))
    (fun j => div_nonneg (hξ j) (le_of_lt hbmax))
    hscaled ρ σ i hU hb hsi

end FairDivision.FE.Hardness
