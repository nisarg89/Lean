import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedCoding
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessPriceThreshold

/-!
# Zero-valued source goods keep zero prices

If all source agents value a good at zero, its copied column is zero
for every population of the expanded market. The normalized common
improvement dual therefore assigns it price zero, and the cutoff does
not alter that price. This supplies the minimum-price condition in the
recovered restricted-HZ market.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A source good that every source agent values at zero becomes an
all-zero column, including for the interpolation agents. -/
theorem expandedZeroSourceGood_zeroColumn {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (g : Fin n) (c : Fin k)
    (hzero : ∀ i, u i g = 0)
    (a : Fin (expandedAgentCount n k T)) :
    expandedSquareValueExplicit (d := d) u a
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  have hraw : ∀ b : ExpandedAgent n k T,
      expandedValue (d := d) u b
        (Sum.inl (Sum.inl (g, c)) : ExpandedGood n k T d) = 0 := by
    intro b
    rcases b with (b | ⟨i, t⟩)
    · rcases b with (⟨i, a'⟩ | ⟨i, a'⟩)
      · simpa [expandedValue] using hzero i
      · rfl
    · simp [expandedValue, interpolationValue, hzero i]
  simpa only [expandedSquareValueExplicit, Equiv.symm_apply_apply] using
    hraw ((expandedAgentCode n k T).symm a)

/-- Normalized identical/zero-column prices vanish on copied goods
that all source agents value at zero. -/
theorem expandedZeroSourceGood_price_zero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (hprice : ∀ h,
      (∀ a, expandedSquareValueExplicit (d := d) u a h = 0) → p h = 0)
    (g : Fin n) (c : Fin k)
    (hzero : ∀ i, u i g = 0) :
    p (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  exact hprice _ (fun a => expandedZeroSourceGood_zeroColumn u g c hzero a)

/-- The small-price cutoff retains zero price on each copy of an
all-zero source good. -/
theorem expandedZeroSourceGood_cutoffPrice_zero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hprice : ∀ h,
      (∀ a, expandedSquareValueExplicit (d := d) u a h = 0) → p h = 0)
    (g : Fin n) (c : Fin k)
    (hzero : ∀ i, u i g = 0) :
    priceAfterCutoff p ρ
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  have hp := expandedZeroSourceGood_price_zero u p hprice g c hzero
  simp [priceAfterCutoff, hp, hρ]

end FairDivision.FE.Hardness
