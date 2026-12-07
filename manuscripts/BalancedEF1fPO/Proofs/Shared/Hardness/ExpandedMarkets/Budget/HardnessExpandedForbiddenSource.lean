import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceProjection

/-!
# Forbidden source pairs inside the expanded market

When a source agent has zero value for an original good, all her copied
rows and interpolation rows value every copy at zero. If that good
keeps positive cutoff price, all their holdings are counted in the
expanded forbidden mass. This is the pointwise bridge needed before
summing the manuscript's deletion budget.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Original copied agents preserve their source value on every copy of
an original good. -/
theorem expandedOriginalSource_zeroValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i g : Fin n) (a c : Fin k) (hu : u i g = 0) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  simp [expandedSquareValueExplicit, expandedValue, hu]

/-- An interpolation agent never values an original good whose source
endpoint has value zero. -/
theorem expandedInterpolationSource_zeroValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i g : Fin n) (t : Fin (2 * T - 1)) (c : Fin k)
    (hu : u i g = 0) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inr (i, t)))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  simp [expandedSquareValueExplicit, expandedValue, interpolationValue, hu]

/-- An original copied assignment forbidden at source prices belongs
to the expanded forbidden-mass filter. -/
theorem expandedOriginalSource_forbidden {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hp : ∀ h, 0 ≤ p h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (i g : Fin n) (a c : Fin k)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0)
    (hu : u i g = 0) :
    IsExpandedForbiddenAssignment (d := d) u p ρ
      (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) := by
  have hqnonneg : 0 ≤ expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    (priceAfterCutoff_bounds p ρ hp _).1
  have hqpos : 0 < expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    lt_of_le_of_ne hqnonneg (Ne.symm hq)
  rw [expandedSourceCutoffPrice_eq_copy u p ρ hidentical c₀ g c] at hqpos
  exact ⟨⟨g, c, rfl⟩,
    expandedOriginalSource_zeroValue u i g a c hu, hqpos⟩

/-- The same forbidden-mass filter captures interpolation holdings
whose source endpoint values the good at zero. -/
theorem expandedInterpolationSource_forbidden {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hp : ∀ h, 0 ≤ p h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (i g : Fin n) (t : Fin (2 * T - 1)) (c : Fin k)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0)
    (hu : u i g = 0) :
    IsExpandedForbiddenAssignment (d := d) u p ρ
      (expandedAgentCode n k T (Sum.inr (i, t)))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) := by
  have hqnonneg : 0 ≤ expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    (priceAfterCutoff_bounds p ρ hp _).1
  have hqpos : 0 < expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    lt_of_le_of_ne hqnonneg (Ne.symm hq)
  rw [expandedSourceCutoffPrice_eq_copy u p ρ hidentical c₀ g c] at hqpos
  exact ⟨⟨g, c, rfl⟩,
    expandedInterpolationSource_zeroValue u i g t c hu, hqpos⟩


/-- Added reference agents value every copied original good at zero. -/
theorem expandedReferenceSource_zeroValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (i g : Fin n) (a c : Fin k) :
    expandedSquareValueExplicit (d := d) u
      (expandedAgentCode n k T (Sum.inl (Sum.inr (i, a))))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) = 0 := by
  simp [expandedSquareValueExplicit, expandedValue]

/-- A reference-agent holding of a positive-cutoff-price original good
is included in the expanded forbidden-mass filter. -/
theorem expandedReferenceSource_forbidden {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (ρ : ℝ) (hp : ∀ h, 0 ≤ p h)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (c₀ : Fin k) (i g : Fin n) (a c : Fin k)
    (hq : expandedSourceCutoffPrice (d := d) p ρ c₀ g ≠ 0) :
    IsExpandedForbiddenAssignment (d := d) u p ρ
      (expandedAgentCode n k T (Sum.inl (Sum.inr (i, a))))
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) := by
  have hqnonneg : 0 ≤ expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    (priceAfterCutoff_bounds p ρ hp _).1
  have hqpos : 0 < expandedSourceCutoffPrice (d := d) p ρ c₀ g :=
    lt_of_le_of_ne hqnonneg (Ne.symm hq)
  rw [expandedSourceCutoffPrice_eq_copy u p ρ hidentical c₀ g c] at hqpos
  exact ⟨⟨g, c, rfl⟩,
    expandedReferenceSource_zeroValue u i g a c, hqpos⟩

end FairDivision.FE.Hardness
