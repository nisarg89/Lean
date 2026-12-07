import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessNormalizedSpending

/-!
# Spending, welfare-weight, and slack bounds after normalization

This gathers three consequences of the manuscript's largest-spending
normalization. The numerical bound remains a visible premise; the later
parameter-selection module derives it from the chosen constants.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Uniform near-unit spending and positive welfare weights of the scaled
expanded dual, together with an individual scaled slack bound. -/
theorem expandedNormalized_spendingWeightSlack {n k T d : ℕ}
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
    (he : 0 ≤ e)
    (hα : ∀ i, 0 ≤ α i) (hξ : ∀ i, 0 ≤ ξ i)
    (hs : ∀ i, 0 ≤ s i)
    (hαmax : ∀ i, α i ≤ αmax) (hαmax0 : 0 ≤ αmax)
    (hk : 0 < k) (hT : 0 < T)
    (i₀ : Fin n) (a₀ : Fin k)
    (hbmax : 0 < bmax)
    (hupper : ∀ i, matchingSpending p x i ≤ bmax)
    (jmax : Fin (expandedAgentCount n k T))
    (hattain : matchingSpending p x jmax = bmax)
    (hM : αmax ≤ M * bmax)
    (hS : (∑ q : Fin (expandedAgentCount n k T), s q) ≤ σ * bmax)
    (hbudget :
      2 * M * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * σ ≤ ρ)
    (hU : ∀ i,
      crossValue (expandedSquareValueExplicit (d := d) u) x i i ≤ 1) :
    (∀ j, 1 - ρ ≤ matchingSpending (fun g => p g / bmax) x j ∧
      matchingSpending (fun g => p g / bmax) x j ≤ 1) ∧
    (∀ j, 1 - ρ - σ ≤ α j / bmax) ∧
    (∀ j, s j / bmax ≤ σ) := by
  have hspend (j : Fin (expandedAgentCount n k T)) :=
    expandedAgent_normalizedSpending_bounds u x α ξ p s
      e αmax bmax M σ ρ hsource hx hEF hsupport he hα hαmax hαmax0
      hk hT i₀ a₀ hbmax hupper jmax hattain hM hS hbudget j
  have hweight (j : Fin (expandedAgentCount n k T)) :
      1 - ρ - σ ≤ α j / bmax :=
    normalizedWeight_ge_of_totalSlack
      (expandedSquareValueExplicit (d := d) u) x α ξ p s
      bmax ρ σ hbmax hsupport hα hξ hs hS j (hU j) (hspend j).1
  have hslack (j : Fin (expandedAgentCount n k T)) :
      s j / bmax ≤ σ := by
    have hsingle : s j ≤ ∑ i : Fin (expandedAgentCount n k T), s i :=
      Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ j)
    apply (div_le_iff₀ hbmax).2
    linarith [hsingle, hS]
  exact ⟨hspend, hweight, hslack⟩

end FairDivision.FE.Hardness
