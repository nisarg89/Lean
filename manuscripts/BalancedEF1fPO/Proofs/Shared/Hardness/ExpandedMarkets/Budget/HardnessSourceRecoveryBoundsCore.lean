import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceBudgetCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceUtilityCorrection

/-!
# Shared source completion with explicit actual mass estimates

The existing positive-price fill, zero-price fill, and supported row repair
are invoked ONCE. Each market facade supplies its proved retained matrix,
allowed matching, row-surplus allowance, and positive-column shortfall.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- The same source completion and correction proof with its two total
mass allowances exposed, independent of any market's population codes. -/
theorem exists_sourceRecoveryBounds_of_estimates {n : ℕ}
    (u Y : Fin n → Fin n → ℝ) (q : Fin n → ℝ) (f : Fin n → Fin n)
    (M R D : ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g) (hu1 : ∀ i g, u i g ≤ 1)
    (hY0 : ∀ i g, 0 ≤ Y i g) (hColumn : ∀ g, (∑ i, Y i g) ≤ 1)
    (hSupport : SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hf : Function.Injective f) (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g) (hqM : ∀ g, q g ≤ M) (hM : 0 ≤ M)
    (hRow : (∑ i, rowSurplus Y i) ≤ R)
    (hShortfall : (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0), columnShortfall Y g) ≤ D) :
    ∃ Yfull Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Yfull ∧
      SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      IsColumnStochastic Z ∧ SupportedOn (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤ 2 * n * (R + D) ∧
      (∀ i, (∑ g, q g * Z i g) ≤ (∑ g, q g * Y i g) +
        M * (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0), columnShortfall Y g) +
        M * (2 * n * (R + D))) ∧
      (∀ i, (∑ g, u i g * Y i g) ≤ (∑ g, u i g * Z i g) + 2 * n * (R + D)) := by
  obtain ⟨Yfull, Z, hFull, hFullSupport, hMono, hZ, hZSupport, hRows, hL1Raw, hPriceRaw⟩ :=
    exists_sourceCompletion_withBudget u q Y f M hY0 hColumn hSupport hf hfAllowed hq0 hqM hM
  have hBudget : (∑ i, rowSurplus Y i) +
      (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0), columnShortfall Y g) ≤ R + D :=
    add_le_add hRow hShortfall
  have hL1 : (∑ i : Fin n, ∑ g : Fin n, |Z i g - Yfull i g|) ≤ 2 * n * (R + D) :=
    hL1Raw.trans (mul_le_mul_of_nonneg_left hBudget (by positivity))
  have hPrice (i : Fin n) : (∑ g, q g * Z i g) ≤ (∑ g, q g * Y i g) +
      M * (∑ g ∈ Finset.univ.filter (fun g : Fin n => q g ≠ 0), columnShortfall Y g) +
      M * (2 * n * (R + D)) := by
    have hCorrection := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hBudget (by positivity : (0 : ℝ) ≤ 2 * n)) hM
    linarith [hPriceRaw i]
  refine ⟨Yfull, Z, hFull, hFullSupport, hMono, hZ, hZSupport, hRows, hL1, hPrice, ?_⟩
  intro i
  exact sourceUtility_retained_le_corrected_add_L1 u Y Yfull Z (2 * n * (R + D))
    hu0 hu1 hMono hL1 i

end FairDivision.FE.Hardness
