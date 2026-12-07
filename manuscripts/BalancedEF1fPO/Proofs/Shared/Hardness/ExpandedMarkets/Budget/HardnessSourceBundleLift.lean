import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedPrices
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessBudgetUtility

/-!
# Testing a source budget bundle in the expanded market

Fix one copy index `c₀` and place the source bundle on that copy of
each original good, with no mass on the added goods. This preserves
mass, source utility for every original-agent copy, and expenditure at
the designated cutoff source prices. It lets the compiled expanded
itemwise dual inequality test an arbitrary source HZ budget bundle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A source bundle, supported on one chosen copy of each original good
inside the explicitly coded expanded market. -/
noncomputable def expandedSourceBundleLift {n k T d : ℕ}
    (y : Fin n → ℝ) (c₀ : Fin k)
    (h : Fin (expandedAgentCount n k T)) : ℝ :=
  match (expandedGoodCode n k T d).symm h with
  | .inl (.inl (g, c)) => if c = c₀ then y g else 0
  | _ => 0

/-- The lift places exactly `y_g` on the designated copy of good `g`. -/
theorem expandedSourceBundleLift_original {n k T d : ℕ}
    (y : Fin n → ℝ) (c₀ : Fin k) (g : Fin n) (c : Fin k) :
    expandedSourceBundleLift (d := d) y c₀
      (expandedGoodCode n k T d (Sum.inl (Sum.inl (g, c)))) =
        if c = c₀ then y g else 0 := by
  simp [expandedSourceBundleLift]

/-- The lifted bundle has the same total mass as the source bundle. -/
theorem expandedSourceBundleLift_mass {n k T d : ℕ}
    (y : Fin n → ℝ) (c₀ : Fin k) :
    (∑ h : Fin (expandedAgentCount n k T),
      expandedSourceBundleLift (d := d) y c₀ h) =
        ∑ g : Fin n, y g := by
  classical
  let code := expandedGoodCode n k T d
  calc
    _ = ∑ z : ExpandedGood n k T d,
        expandedSourceBundleLift (d := d) y c₀ (code z) :=
          (Equiv.sum_comp code
            (expandedSourceBundleLift (d := d) y c₀)).symm
    _ = ∑ g : Fin n, y g := by
      simp [expandedSourceBundleLift, code,
        Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- A nonnegative source bundle lifts to a nonnegative expanded bundle. -/
theorem expandedSourceBundleLift_nonneg {n k T d : ℕ}
    (y : Fin n → ℝ) (c₀ : Fin k)
    (hy : ∀ g, 0 ≤ y g)
    (h : Fin (expandedAgentCount n k T)) :
    0 ≤ expandedSourceBundleLift (d := d) y c₀ h := by
  unfold expandedSourceBundleLift
  split
  · split
    · exact hy _
    · exact le_refl 0
  · exact le_refl 0

/-- Cutoff-price expenditure of the lifted bundle equals source
expenditure at the designated source cutoff price. -/
theorem expandedSourceBundleLift_cutoffCost {n k T d : ℕ}
    (p : Fin (expandedAgentCount n k T) → ℝ) (ρ : ℝ)
    (y : Fin n → ℝ) (c₀ : Fin k) :
    (∑ h : Fin (expandedAgentCount n k T),
      expandedSourceBundleLift (d := d) y c₀ h *
        priceAfterCutoff p ρ h) =
      ∑ g : Fin n,
        y g * expandedSourceCutoffPrice (d := d) p ρ c₀ g := by
  classical
  let code := expandedGoodCode n k T d
  calc
    _ = ∑ z : ExpandedGood n k T d,
        expandedSourceBundleLift (d := d) y c₀ (code z) *
          priceAfterCutoff p ρ (code z) :=
            (Equiv.sum_comp code (fun h =>
              expandedSourceBundleLift (d := d) y c₀ h *
                priceAfterCutoff p ρ h)).symm
    _ = _ := by
      simp [expandedSourceBundleLift, expandedSourceCutoffPrice,
        code, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- An original-agent copy values the lifted bundle exactly as its
source agent values the source bundle. -/
theorem expandedSourceBundleLift_originalValue {n k T d : ℕ}
    (u : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (c₀ : Fin k)
    (i : Fin n) (a : Fin k) :
    (∑ h : Fin (expandedAgentCount n k T),
      expandedSourceBundleLift (d := d) y c₀ h *
        expandedSquareValueExplicit (d := d) u
          (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) h) =
      ∑ g : Fin n, y g * u i g := by
  classical
  let code := expandedGoodCode n k T d
  calc
    _ = ∑ z : ExpandedGood n k T d,
        expandedSourceBundleLift (d := d) y c₀ (code z) *
          expandedSquareValueExplicit (d := d) u
            (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a))))
            (code z) :=
            (Equiv.sum_comp code (fun h =>
              expandedSourceBundleLift (d := d) y c₀ h *
                expandedSquareValueExplicit (d := d) u
                  (expandedAgentCode n k T (Sum.inl (Sum.inl (i, a)))) h)).symm
    _ = _ := by
      simp [expandedSourceBundleLift, expandedSquareValueExplicit,
        expandedValue, code, Fintype.sum_sum_type,
        Fintype.sum_prod_type]

end FairDivision.FE.Hardness
