import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalRawDualWorker

/-!
# Positive expenditure scale from an exact copied-market dual

The manuscript's expenditure argument is shared with the physical
actual-dual decoder through `expandedRationalRawDual_of_givenCommonDual`.
This existence interface retains its original statement and proof choice.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open RationalCommonLP

theorem exists_expandedRationalRawDual_of_robust
    {n k T d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hd : 0 < d)
    (hdiv : d ∣ k) (hT : 2 * T ≤ k)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      (u i g : ℝ) = 0 ∨
      (u i g : ℝ) = 1 / 2 ∨
      (u i g : ℝ) = 1)
    (hclasses : SourceClassCovered
      (fun i g => (u i g : ℝ)))
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℚ)
    (hx : IsMatchingFractional
      (fun a g => (x a g : ℝ)))
    (e c : ℝ)
    (hEF : AdditiveEF e
      (expandedSquareValueExplicit (d := d)
        (fun i g => (u i g : ℝ)))
      (fun a g => (x a g : ℝ)))
    (he0 : 0 ≤ e) (hesmall : e ≤ 1 / 1200)
    (hθsmall : 1 / (d : ℝ) ≤ 1 / 1200)
    (hc : c ≤ (1 / 24 : ℝ) / 2)
    (hrobust :
      commonGainSup
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ)) ≤
      c / (expandedAgentCount n k T : ℝ)) :
    ∃ α ξ p s : Fin (expandedAgentCount n k T) → ℚ,
    ∃ bmax : ℚ,
    ∃ jmax imax : Fin (expandedAgentCount n k T),
      (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ g, 0 ≤ p g) ∧
      IsMatchingPriceSupport
        (expandedSquareValueExplicit (d := d)
          (fun i g => (u i g : ℝ)))
        (fun a g => (x a g : ℝ))
        (fun i => (α i : ℝ))
        (fun i => (ξ i : ℝ))
        (fun g => (p g : ℝ))
        (fun i => (s i : ℝ)) ∧
      (∀ i, 0 ≤ s i) ∧
      ((∑ i, s i : ℚ) : ℝ) ≤
        c / (expandedAgentCount n k T : ℝ) ∧
      (∀ g h,
        (∀ a, expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a g =
          expandedSquareValueExplicit (d := d)
            (fun i j => (u i j : ℝ)) a h) →
        p g = p h) ∧
      (∀ g,
        (∀ a, expandedSquareValueExplicit (d := d)
          (fun i j => (u i j : ℝ)) a g = 0) →
        p g = 0) ∧
      (∀ m : ℚ, (∀ i, α i ≤ m) → ∀ g, p g ≤ m) ∧
      0 < bmax ∧
      (∀ i, spendingRat p x i ≤ bmax) ∧
      spendingRat p x jmax = bmax ∧
      (∀ i, α i ≤ α imax) ∧
      1 / (expandedAgentCount n k T : ℝ) ≤ (α imax : ℝ) ∧
      (1 / 24 : ℝ) * (1 / (d : ℝ)) * (α imax : ℝ) ≤
        6 * (bmax : ℝ) := by
  obtain ⟨α, ξ, p, s, hα, hαsum, hξ, hp,
    hsupport, hsnonneg, hsum, hidentical, hzero, hprice⟩ :=
    exists_expandedRationalCommonDual hn hk u hsource x hx
  refine ⟨α, ξ, p, s, ?_⟩
  exact expandedRationalRawDual_of_givenCommonDual
    hn hk hd hdiv hT u hsource hclasses x hx e c hEF he0 hesmall hθsmall hc hrobust
    α ξ p s hα hαsum hξ hp hsupport hsnonneg hsum hidentical hzero hprice

end FairDivision.FE.Hardness
