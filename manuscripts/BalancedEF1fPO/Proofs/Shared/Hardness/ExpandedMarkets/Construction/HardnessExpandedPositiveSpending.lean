import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedWeightSpending

/-!
# The largest expanded-market expenditure is positive

The universal-good price argument both bounds the largest welfare weight
relative to the largest expenditure and proves that expenditure is strictly
positive. This allows the manuscript's division by `bmax`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A unit utility gap and sufficiently small total dual error force a
strictly positive maximum expenditure. The same witness records the weight
comparison used by all subsequent normalization estimates. -/
theorem exists_expandedPositiveMaxSpending {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (hx : IsMatchingFractional x)
    (hα : ∀ i, 0 ≤ α i)
    (hαsum : (∑ i, α i) = 1)
    (hp : ∀ g, 0 ≤ p g)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hsnonneg : ∀ i, 0 ≤ s i)
    (hcommon : ∀ g ∈ expandedUniversalSet n k T d,
      ∀ h ∈ expandedUniversalSet n k T d, p g = p h)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ i,
      crossValue (expandedSquareValueExplicit (d := d) u) x i i ≤ 1 - δ)
    (hS : (∑ i, s i) ≤ δ / (2 * (expandedAgentCount n k T : ℝ))) :
    ∃ bmax : ℝ,
      ∃ jmax imax : Fin (expandedAgentCount n k T),
        0 < bmax ∧
        (∀ i, matchingSpending p x i ≤ bmax) ∧
        matchingSpending p x jmax = bmax ∧
        (∀ i, α i ≤ α imax) ∧
        1 / (expandedAgentCount n k T : ℝ) ≤ α imax ∧
        δ * (1 / (d : ℝ)) * α imax ≤ 6 * bmax := by
  classical
  have hA : 0 < expandedAgentCount n k T := by
    unfold expandedAgentCount
    have hcopy : 0 < 2 * k * n :=
      Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hk) hn
    omega
  have hUreal : (0 : ℝ) < universalGoodCount n k d := by
    rw [universalGoodCount_ratio n k d hd hdiv]
    positivity
  have hU : 0 < universalGoodCount n k d := Nat.cast_pos.mp hUreal
  obtain ⟨jmax, _, hjmax⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset (Fin (expandedAgentCount n k T)))
      (fun j => matchingSpending p x j)
      ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  let bmax := matchingSpending p x jmax
  have hbupper : ∀ i, matchingSpending p x i ≤ bmax :=
    fun i => hjmax i (Finset.mem_univ _)
  obtain ⟨imax, himax, hrecip, hbound⟩ :=
    expanded_maxWeight_spending_bound hn hk hd hdiv hT
      u x α ξ p s hx hα hαsum hp hsupport hsnonneg hcommon
      δ (le_of_lt hδ) hgap hS ⟨0, hU⟩ bmax hbupper
  have hAreal : (0 : ℝ) < expandedAgentCount n k T :=
    Nat.cast_pos.mpr hA
  have himaxpos : 0 < α imax :=
    lt_of_lt_of_le (one_div_pos.mpr hAreal) hrecip
  have hdreal : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpositive : 0 < δ * (1 / (d : ℝ)) * α imax :=
    mul_pos (mul_pos hδ (one_div_pos.mpr hdreal)) himaxpos
  have hbpos : 0 < bmax := by linarith [hbound]
  exact ⟨bmax, jmax, imax, hbpos, hbupper, rfl,
    himax, hrecip, hbound⟩

end FairDivision.FE.Hardness
