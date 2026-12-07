import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPartialPathSpending
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedPathCover
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedIdenticalSpending

/-!
# Spending synchronization in the full expanded market

Every expanded agent is connected to an added reference row by her
interpolation path. Added reference rows have the same valuation, so
they can all be compared with one fixed reference row. This follows
the manuscript's two-connection argument and retains its `8S` global
dual-slack allowance.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Every expanded row has spending close to one chosen added
reference row. The result includes intermediate path vertices. -/
theorem expandedAgent_fixedReference_spendingBound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax : ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hk : 0 < k) (hT : 0 < T)
    (i₀ : Fin n) (a₀ : Fin k)
    (j : Fin (expandedAgentCount n k T)) :
    |matchingSpending p x j -
      matchingSpending p x
        (expandedAgentCode n k T (Sum.inl (Sum.inr (i₀, a₀))))| ≤
      αmax * (1 / (T : ℝ) + 1 / ((2 * T : ℕ) : ℝ) +
        6 * (T : ℝ) * e + e) +
        4 * (∑ q : Fin (expandedAgentCount n k T), s q) := by
  obtain ⟨i, a, t, ht, hj⟩ :=
    expandedAgent_exists_pathVertex n k T hk hT j
  let own := expandedAgentCode n k T (Sum.inl (Sum.inr (i, a)))
  let fixed := expandedAgentCode n k T (Sum.inl (Sum.inr (i₀, a₀)))
  let S : ℝ := ∑ q : Fin (expandedAgentCount n k T), s q
  have hpath := expandedPath_partial_spendingGlobal u x α ξ p s
    e αmax hsource hx hEF hsupport he hαnonneg hαmax hα hT
    i a t ht
  have hown : expandedPathAgentNat n k T i a 0 = own :=
    expandedPathAgentNat_zero n k T i a
  have hpath' :
      |matchingSpending p x j - matchingSpending p x own| ≤
        αmax * (1 / (T : ℝ) + 1 / ((2 * T : ℕ) : ℝ) +
          6 * (T : ℝ) * e) + 2 * S := by
    simpa only [hj, hown, S] using hpath
  have href := expandedReferences_spendingBound u x α ξ p s
    e αmax hx hEF hsupport he hαnonneg hαmax i₀ i a₀ a
  have href' :
      |matchingSpending p x own - matchingSpending p x fixed| ≤
        αmax * e + s own + s fixed := by
    simpa only [own, fixed, add_comm, add_left_comm, add_assoc] using href
  have hs : ∀ q, 0 ≤ s q := matchingPriceSupport_slack_nonneg
    (expandedSquareValueExplicit (d := d) u) x α ξ p s hx hsupport
  have hownSlack : s own ≤ S := by
    exact Finset.single_le_sum (fun q _ => hs q) (Finset.mem_univ own)
  have hfixedSlack : s fixed ≤ S := by
    exact Finset.single_le_sum (fun q _ => hs q) (Finset.mem_univ fixed)
  have htriangle :
      |matchingSpending p x j - matchingSpending p x fixed| ≤
        |matchingSpending p x j - matchingSpending p x own| +
          |matchingSpending p x own - matchingSpending p x fixed| :=
    abs_sub_le _ _ _
  change |matchingSpending p x j - matchingSpending p x fixed| ≤ _
  linarith

/-- Manuscript spending synchronization: any two expanded agents differ
by at most twice the reference-path coefficient plus `8S`. -/
theorem expandedAgents_spendingDifferenceBound {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (e αmax : ℝ)
    (hsource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (hx : IsMatchingFractional x)
    (hEF : AdditiveEF e (expandedSquareValueExplicit (d := d) u) x)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (he : 0 ≤ e) (hαnonneg : ∀ i, 0 ≤ α i)
    (hαmax : ∀ i, α i ≤ αmax) (hα : 0 ≤ αmax)
    (hk : 0 < k) (hT : 0 < T)
    (i₀ : Fin n) (a₀ : Fin k)
    (j₁ j₂ : Fin (expandedAgentCount n k T)) :
    |matchingSpending p x j₁ - matchingSpending p x j₂| ≤
      2 * αmax * (2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e) +
        8 * (∑ q : Fin (expandedAgentCount n k T), s q) := by
  let fixed := expandedAgentCode n k T (Sum.inl (Sum.inr (i₀, a₀)))
  have h₁ := expandedAgent_fixedReference_spendingBound u x α ξ p s
    e αmax hsource hx hEF hsupport he hαnonneg hαmax hα
    hk hT i₀ a₀ j₁
  have h₂ := expandedAgent_fixedReference_spendingBound u x α ξ p s
    e αmax hsource hx hEF hsupport he hαnonneg hαmax hα
    hk hT i₀ a₀ j₂
  have htriangle :
      |matchingSpending p x j₁ - matchingSpending p x j₂| ≤
        |matchingSpending p x j₁ - matchingSpending p x fixed| +
          |matchingSpending p x fixed - matchingSpending p x j₂| :=
    abs_sub_le _ _ _
  have hTreal : (0 : ℝ) < T := by exact_mod_cast hT
  have hdouble : 1 / (T : ℝ) =
      2 * (1 / ((2 * T : ℕ) : ℝ)) := by
    have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTreal
    push_cast
    field_simp [hTne]
  have hrecip : 0 ≤ 1 / ((2 * T : ℕ) : ℝ) := by positivity
  have htwo : (2 : ℝ) / (T : ℝ) = 2 * (1 / (T : ℝ)) := by ring
  have hcoef :
      1 / (T : ℝ) + 1 / ((2 * T : ℕ) : ℝ) +
        6 * (T : ℝ) * e + e ≤
      2 / (T : ℝ) + 6 * (T : ℝ) * e + 2 * e := by
    rw [htwo, hdouble]
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcoef hα
  rw [abs_sub_comm (matchingSpending p x fixed)
    (matchingSpending p x j₂)] at htriangle
  nlinarith

end FairDivision.FE.Hardness
