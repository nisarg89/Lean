import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceBundleLift

/-!
# Testing a source budget bundle against an expanded original agent

A source bundle is placed on one designated copy of every original
item. The expanded dual estimate then bounds its source utility by
the current expanded bundle utility plus the manuscript's small error.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The exact expanded-market dual bound for an arbitrary affordable
source bundle. This is the source-bundle test in the restricted-HZ
recovery, before averaging across original-agent copies. -/
theorem expandedSourceBundle_budgetUtility {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ σ : ℝ) (c₀ : Fin k)
    (y : Fin n → ℝ)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin n, y g) = 1)
    (hbudget : (∑ g : Fin n,
      y g * expandedSourceCutoffPrice (d := d) p ρ c₀ g) ≤ 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hdenom : 0 < 1 - 2 * ρ)
    (i : Fin n) (a : Fin k)
    (hweight : 1 - 2 * ρ ≤
      α (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hspend : 1 - ρ ≤ matchingSpending p x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hslack : s (expandedAgentCode n k T
      (Sum.inl (Sum.inl (i, a)))) ≤ σ) :
    (∑ g : Fin n, y g * u i g) ≤
      crossValue (expandedSquareValueExplicit (d := d) u) x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) +
      (2 * ρ + σ) / (1 - 2 * ρ) := by
  let b := expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))
  let z := expandedSourceBundleLift (T := T) (d := d) y c₀
  have hz0 : ∀ h, 0 ≤ z h :=
    expandedSourceBundleLift_nonneg y c₀ hy
  have hzmass : (∑ h : Fin (expandedAgentCount n k T), z h) = 1 := by
    calc
      _ = ∑ g : Fin n, y g := expandedSourceBundleLift_mass (d := d) y c₀
      _ = 1 := hmass
  have hzbudget :
      (∑ h : Fin (expandedAgentCount n k T),
        z h * priceAfterCutoff p ρ h) ≤ 1 := by
    rw [show (∑ h : Fin (expandedAgentCount n k T),
      z h * priceAfterCutoff p ρ h) =
        ∑ g : Fin n,
          y g * expandedSourceCutoffPrice (d := d) p ρ c₀ g from
      expandedSourceBundleLift_cutoffCost p ρ y c₀]
    exact hbudget
  have hbound := matchingPriceSupport_cutoffBudgetUtility
    (expandedSquareValueExplicit (d := d) u) x α ξ p s z
    ρ σ hsupport hz0 hzmass hzbudget hρ hσ hdenom b
    hweight hspend hslack
  simpa only [z, b, expandedSourceBundleLift_originalValue] using hbound

/-- The manuscript's numerical version of the source-bundle test. -/
theorem expandedSourceBundle_budgetUtility_lt_fiveRho {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (x : Fin (expandedAgentCount n k T) →
      Fin (expandedAgentCount n k T) → ℝ)
    (α ξ p s : Fin (expandedAgentCount n k T) → ℝ)
    (ρ σ : ℝ) (c₀ : Fin k)
    (y : Fin n → ℝ)
    (hsupport : IsMatchingPriceSupport
      (expandedSquareValueExplicit (d := d) u) x α ξ p s)
    (hy : ∀ g, 0 ≤ y g)
    (hmass : (∑ g : Fin n, y g) = 1)
    (hbudget : (∑ g : Fin n,
      y g * expandedSourceCutoffPrice (d := d) p ρ c₀ g) ≤ 1)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 100)
    (hσ : 0 ≤ σ) (hσsmall : σ ≤ ρ / 10000)
    (i : Fin n) (a : Fin k)
    (hweight : 1 - 2 * ρ ≤
      α (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hspend : 1 - ρ ≤ matchingSpending p x
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))))
    (hslack : s (expandedAgentCode n k T
      (Sum.inl (Sum.inl (i, a)))) ≤ σ) :
    (∑ g : Fin n, y g * u i g) <
      crossValue (expandedSquareValueExplicit (d := d) u) x
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
        (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) +
      5 * ρ := by
  have hdenom : 0 < 1 - 2 * ρ := by linarith
  have hbase := expandedSourceBundle_budgetUtility u x α ξ p s
    ρ σ c₀ y hsupport hy hmass hbudget (le_of_lt hρ) hσ hdenom
    i a hweight hspend hslack
  have herror := budgetUtility_error_lt_fiveRho ρ σ hρ hρsmall hσsmall
  linarith

end FairDivision.FE.Hardness
