import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedColumns
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceThreshold
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessZeroSourcePrices

/-!
# Common prices on copies of one original good

The expanded market copies each source good `k` times. The copied
columns have exactly the same valuation vector, so the normalized
common-improvement dual assigns them one common price. This is the
price used when averaging copied bundles back to the source market.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Copies of a fixed source good are identical columns in the
explicitly coded square matching market. -/
theorem expandedOriginalGood_identicalColumns {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (g : Fin n) (c c' : Fin k)
    (a : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u a
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) =
    expandedSquareValueExplicit (d := d) u a
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c')))) := by
  simp [expandedSquareValueExplicit, expandedValue]

/-- Identical-column normalization makes the prices of all copied
versions of one source good equal. -/
theorem expandedOriginalGood_pricesEqual {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (g : Fin n) (c c' : Fin k) :
    p (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) =
      p (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c')))) := by
  exact hidentical _ _
    (expandedOriginalGood_identicalColumns u g c c')

/-- The source-good price remains independent of the copy index after
small prices are zeroed. -/
theorem expandedOriginalGood_cutoffPricesEqual {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (g : Fin n) (c c' : Fin k) :
    priceAfterCutoff p ρ
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) =
    priceAfterCutoff p ρ
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c')))) := by
  exact priceAfterCutoff_eq_of_price_eq p ρ _ _
    (expandedOriginalGood_pricesEqual u p hidentical g c c')


/-- Use any designated original-good copy to name the source price after
the cutoff. Identical-column normalization makes this independent of the
chosen copy. -/
noncomputable def expandedSourceCutoffPrice {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (c₀ : Fin k) (g : Fin n) : ℝ :=
  priceAfterCutoff p ρ
    (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c₀))))

/-- Every copied good has its designated source price. -/
theorem expandedSourceCutoffPrice_eq_copy {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (g : Fin n) (c : Fin k) :
    expandedSourceCutoffPrice (d := d) p ρ c₀ g =
      priceAfterCutoff p ρ
        (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) := by
  exact expandedOriginalGood_cutoffPricesEqual u p ρ hidentical g c₀ c



/-- Nonnegative expanded prices give nonnegative source cutoff prices. -/
theorem expandedSourceCutoffPrice_nonneg {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (hp : ∀ h, 0 ≤ p h) (c₀ : Fin k) (g : Fin n) :
    0 ≤ expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
  (priceAfterCutoff_bounds p ρ hp _).1

/-- A source good valued at zero by every agent has zero designated
price after the cutoff. -/
theorem expandedSourceCutoffPrice_zero_of_globalZero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hprice : ∀ h,
      (∀ a, expandedSquareValueExplicit (d := d) u a h = 0) → p h = 0)
    (c₀ : Fin k) (g : Fin n) (hzero : ∀ i, u i g = 0) :
    expandedSourceCutoffPrice (d := d) p ρ c₀ g = 0 := by
  exact expandedZeroSourceGood_cutoffPrice_zero u p ρ hρ
    hprice g c₀ hzero

end FairDivision.FE.Hardness
