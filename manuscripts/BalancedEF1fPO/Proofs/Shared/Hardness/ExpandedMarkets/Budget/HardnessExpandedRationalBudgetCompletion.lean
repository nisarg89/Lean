import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedRationalSourceColumnPrice
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPPath
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceUtilityCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceDistanceBounds
import Mathlib.Tactic

/-!
# Rational source completion with expenditure and utility bounds

The explicit column formulas and the exact LP correction return
rational matrices. The same real inequalities used in the manuscript
then bound their expenditure and retained utility loss.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite
open RationalColumnFill
open RationalPathMove
open SupportCorrectionLP

/-- The allowed-edge test is a Boolean over rational source data. -/
def sourceAllowedBool {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (i g : Fin n) : Bool :=
  decide (q g = 0 ∨ 0 < u i g)

theorem sourceAllowedBool_iff {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (i g : Fin n) :
    sourceAllowedBool u q i g = true ↔
      q g = 0 ∨ 0 < u i g := by
  simp [sourceAllowedBool]

/-- All manuscript recovery bounds for the rational column completion
and the actual exact-LP row-correction answer. -/
theorem exists_sourceCompletion_withBudgetRat {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n) (M : ℚ)
    (hYnonneg : ∀ i g, 0 ≤ Y i g)
    (hcol : ∀ g, (∑ i : Fin n, Y i g) ≤ 1)
    (hSupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Y)
    (hfInjective : Function.Injective f)
    (hfAllowed : ∀ g, q g = 0 ∨ 0 < u (f g) g)
    (hq0 : ∀ g, 0 ≤ q g)
    (hqM : ∀ g, q g ≤ M)
    (hM : 0 ≤ M)
    (hu0 : ∀ i g, 0 ≤ u i g)
    (hu1 : ∀ i g, u i g ≤ 1) :
    ∃ Yfull Z : Fin n → Fin n → ℚ,
      IsColumnStochasticRat Yfull ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Yfull ∧
      (∀ i g, Y i g ≤ Yfull i g) ∧
      solveCorrection?
        (sourceAllowedBool u q) Yfull
        (correctionBudget Yfull) = some Z ∧
      IsColumnStochasticRat Z ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Yfull i g : ℝ)|) ≤
        2 * n *
          ((∑ i : Fin n,
            rowSurplus (fun a g => (Y a g : ℝ)) i) +
           (∑ g ∈ Finset.univ.filter
              (fun g : Fin n => q g ≠ 0),
             columnShortfall
               (fun a h => (Y a h : ℝ)) g)) ∧
      (∀ i, (∑ g : Fin n, (q g : ℝ) * (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) *
            (∑ g ∈ Finset.univ.filter
              (fun g : Fin n => q g ≠ 0),
              columnShortfall
                (fun a h => (Y a h : ℝ)) g) +
          (M : ℝ) *
            (2 * n *
              ((∑ j : Fin n,
                rowSurplus (fun a g => (Y a g : ℝ)) j) +
               (∑ g ∈ Finset.univ.filter
                  (fun g : Fin n => q g ≠ 0),
                 columnShortfall
                   (fun a h => (Y a h : ℝ)) g)))) ∧
      (∀ i, (∑ g : Fin n, (u i g : ℝ) * (Y i g : ℝ)) ≤
        (∑ g : Fin n, (u i g : ℝ) * (Z i g : ℝ)) +
          2 * n *
            ((∑ j : Fin n,
              rowSurplus (fun a g => (Y a g : ℝ)) j) +
             (∑ g ∈ Finset.univ.filter
                (fun g : Fin n => q g ≠ 0),
               columnShortfall
                 (fun a h => (Y a h : ℝ)) g))) := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun g => q g ≠ 0)
  let R : ℝ :=
    ∑ i : Fin n, rowSurplus
      (fun a g => (Y a g : ℝ)) i
  let D : ℝ :=
    ∑ g ∈ S, columnShortfall
      (fun a h => (Y a h : ℝ)) g
  let B : ℝ := 2 * n * (R + D)
  let Yfull := fillSourceColumnsRat Y q f
  obtain ⟨hYfull, hYfullSupport, hmono,
      hsurplus, _hpriceExact⟩ :=
    fillSourceColumnsRat_spec u q Y f
      hYnonneg hcol hSupport hfAllowed
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f hfInjective.bijective_of_finite
  have hmatch : ∀ g,
      sourceAllowedBool u q (e g) g = true := by
    intro g
    exact (sourceAllowedBool_iff u q (e g) g).2
      (hfAllowed g)
  have hsupportBool : SupportedOnRat
      (fun i g => sourceAllowedBool u q i g = true)
      Yfull := by
    intro i g hz
    exact (sourceAllowedBool_iff u q i g).2
      (hYfullSupport i g hz)
  obtain ⟨Z, hsolve, hZ, hZrow, hZsupportBool,
      hZcostRaw⟩ :=
    solveCorrection_of_matching
      (sourceAllowedBool u q) e hmatch
      Yfull hYfull hsupportBool
  have hZsupport : SupportedOnRat
      (fun i g => q g = 0 ∨ 0 < u i g) Z := by
    intro i g hz
    exact (sourceAllowedBool_iff u q i g).1
      (hZsupportBool i g hz)
  have hcost :
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Yfull i g : ℝ)|) ≤ B := by
    exact hZcostRaw.trans
      (mul_le_mul_of_nonneg_left hsurplus
        (by positivity))
  have hq0r : ∀ g, 0 ≤ (q g : ℝ) := by
    intro g
    exact_mod_cast hq0 g
  have hqMr : ∀ g, (q g : ℝ) ≤ (M : ℝ) := by
    intro g
    exact_mod_cast hqM g
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hpriceY (i : Fin n) :
      (∑ g : Fin n, (q g : ℝ) * (Yfull i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * D :=
    fillSourceColumnsRat_price_le Y q f M
      hcol hq0 hqM hM i
  have hpriceZ (i : Fin n) :
      (∑ g : Fin n, (q g : ℝ) * (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * D + (M : ℝ) * B := by
    have hnear := weightedRow_le_add_totalL1
      (fun g => (q g : ℝ))
      (fun a g => (Yfull a g : ℝ))
      (fun a g => (Z a g : ℝ))
      (M : ℝ) B hq0r hqMr hMr hcost i
    linarith [hpriceY i]
  have hmonoReal : ∀ i g,
      (Y i g : ℝ) ≤ (Yfull i g : ℝ) := by
    intro i g
    exact_mod_cast hmono i g
  have hu0r : ∀ i g, 0 ≤ (u i g : ℝ) := by
    intro i g
    exact_mod_cast hu0 i g
  have hu1r : ∀ i g, (u i g : ℝ) ≤ 1 := by
    intro i g
    exact_mod_cast hu1 i g
  have hutility (i : Fin n) :
      (∑ g : Fin n, (u i g : ℝ) * (Y i g : ℝ)) ≤
        (∑ g : Fin n, (u i g : ℝ) * (Z i g : ℝ)) + B :=
    sourceUtility_retained_le_corrected_add_L1
      (fun a g => (u a g : ℝ))
      (fun a g => (Y a g : ℝ))
      (fun a g => (Yfull a g : ℝ))
      (fun a g => (Z a g : ℝ))
      B hu0r hu1r hmonoReal hcost i
  exact ⟨Yfull, Z, hYfull, hYfullSupport, hmono,
    hsolve, hZ, hZsupport, hZrow, hcost,
    hpriceZ, hutility⟩

end FairDivision.FE.Hardness
