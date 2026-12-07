import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedPopulations
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessCommonDualNormalized

/-!
# Universal and all-zero columns of the expanded market

Every universal good has the same all-one valuation column; every
balancing good has an all-zero column. The normalized common-improvement
dual therefore gives a common price to the first group and price zero
to the second, exactly as used in the manuscript's price comparison.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The all-zero balancing goods in the explicit square coding. -/
def expandedZeroSet (n k T d : ℕ) :
    Finset (Fin (expandedAgentCount n k T)) :=
  Finset.univ.image (fun g : Fin (zeroGoodCount n k T d) =>
    expandedGoodCode n k T d (Sum.inr g))

/-- Every agent values each universal good at one. -/
theorem expandedUniversal_value_one {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (a : Fin (expandedAgentCount n k T))
    (g : Fin (universalGoodCount n k d)) :
    expandedSquareValueExplicit (d := d) u a
      (expandedGoodCode n k T d (Sum.inl (Sum.inr g))) = 1 := by
  classical
  unfold expandedSquareValueExplicit
  simp [expandedValue]

/-- Every agent values each balancing good at zero. -/
theorem expandedZero_value_zero {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (a : Fin (expandedAgentCount n k T))
    (g : Fin (zeroGoodCount n k T d)) :
    expandedSquareValueExplicit (d := d) u a
      (expandedGoodCode n k T d (Sum.inr g)) = 0 := by
  classical
  unfold expandedSquareValueExplicit
  simp [expandedValue]

/-- The actual universal-good set consists of identical valuation
columns, so the dual's identical-column normalization applies. -/
theorem expandedUniversal_identicalColumns {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (g h : Fin (expandedAgentCount n k T))
    (hg : g ∈ expandedUniversalSet n k T d)
    (hh : h ∈ expandedUniversalSet n k T d) :
    ∀ a, expandedSquareValueExplicit (d := d) u a g =
      expandedSquareValueExplicit (d := d) u a h := by
  obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hh
  intro a
  rw [expandedUniversal_value_one, expandedUniversal_value_one]

/-- The actual balancing-good set consists of globally zero columns. -/
theorem expandedZero_zeroColumn {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (g : Fin (expandedAgentCount n k T))
    (hg : g ∈ expandedZeroSet n k T d) :
    ∀ a, expandedSquareValueExplicit (d := d) u a g = 0 := by
  obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hg
  intro a
  exact expandedZero_value_zero u a g'

/-- Any normalized common-improvement dual prices every universal
column equally and every balancing column at zero. -/
theorem expandedNormalizedPrices {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (p : Fin (expandedAgentCount n k T) → ℝ)
    (hidentical : ∀ g h,
      (∀ a, expandedSquareValueExplicit (d := d) u a g =
        expandedSquareValueExplicit (d := d) u a h) → p g = p h)
    (hzero : ∀ g,
      (∀ a, expandedSquareValueExplicit (d := d) u a g = 0) → p g = 0) :
    (∀ g ∈ expandedUniversalSet n k T d,
      ∀ h ∈ expandedUniversalSet n k T d, p g = p h) ∧
    (∀ g ∈ expandedZeroSet n k T d, p g = 0) := by
  constructor
  · intro g hg h hh
    exact hidentical g h (expandedUniversal_identicalColumns u g h hg hh)
  · intro g hg
    exact hzero g (expandedZero_zeroColumn u g hg)

end FairDivision.FE.Hardness
