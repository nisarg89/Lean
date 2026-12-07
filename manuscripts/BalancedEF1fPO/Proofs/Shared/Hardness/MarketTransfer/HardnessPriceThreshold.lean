import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessForbiddenMass

/-!
# Zeroing small prices in the restricted-HZ recovery

The manuscript sets original-good prices at most `ρ` to zero after
normalizing the supporting-price witness. These elementary pointwise
properties are separated from the expanded-market source-good coding.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Set a price to zero exactly when it is at most the cutoff. -/
noncomputable def priceAfterCutoff {A : ℕ}
    (p : Fin A → ℝ) (ρ : ℝ) : Fin A → ℝ := by
  classical
  exact fun g => if p g ≤ ρ then 0 else p g

/-- Thresholded prices remain nonnegative and do not exceed the
original prices. -/
theorem priceAfterCutoff_bounds {A : ℕ}
    (p : Fin A → ℝ) (ρ : ℝ)
    (hp : ∀ g, 0 ≤ p g) (g : Fin A) :
    0 ≤ priceAfterCutoff p ρ g ∧
      priceAfterCutoff p ρ g ≤ p g := by
  classical
  by_cases h : p g ≤ ρ
  · simp [priceAfterCutoff, h, hp g]
  · simp [priceAfterCutoff, h, hp g]

/-- The threshold changes the price of any good by at most `ρ`. -/
theorem priceAfterCutoff_loss_le {A : ℕ}
    (p : Fin A → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (g : Fin A) :
    p g - priceAfterCutoff p ρ g ≤ ρ := by
  classical
  by_cases h : p g ≤ ρ
  · simpa [priceAfterCutoff, h] using h
  · simp [priceAfterCutoff, h, hρ]

/-- A good keeps positive price precisely when its original price
exceeds the nonnegative cutoff. -/
theorem priceAfterCutoff_pos_iff {A : ℕ}
    (p : Fin A → ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (g : Fin A) :
    0 < priceAfterCutoff p ρ g ↔ ρ < p g := by
  classical
  by_cases h : p g ≤ ρ
  · have hn : ¬ ρ < p g := not_lt.mpr h
    simp [priceAfterCutoff, h, hn]
  · have h' : ρ < p g := lt_of_not_ge h
    have hp : 0 < p g := lt_of_le_of_lt hρ h'
    simp [priceAfterCutoff, h, h', hp]

/-- The cutoff preserves equality of two original prices. -/
theorem priceAfterCutoff_eq_of_price_eq {A : ℕ}
    (p : Fin A → ℝ) (ρ : ℝ) (g h : Fin A)
    (hprice : p g = p h) :
    priceAfterCutoff p ρ g = priceAfterCutoff p ρ h := by
  classical
  simp [priceAfterCutoff, hprice]

end FairDivision.FE.Hardness
