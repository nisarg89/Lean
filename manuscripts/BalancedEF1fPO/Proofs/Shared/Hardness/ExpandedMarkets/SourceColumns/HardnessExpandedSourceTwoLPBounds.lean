import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceTwoLPSolver
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceUtilityCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSourceDistanceBounds
import Mathlib.Tactic

/-!
# Paper's expenditure and utility bounds for the two-LP answer

The first solver's rational column completion obeys the same price and
row-surplus budgets as the paper's explicit matched-column fill.  The
second solver's rational correction obeys the paper's `2n` distance
bound.  These facts suffice for the source expenditure and utility
estimates regardless of which feasible primal each solver selects.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceTwoLP

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SupportCorrectionLP

/-- The actual two-LP answer satisfies all quantitative recovery
inequalities used after the manuscript's matching argument. -/
theorem solveTwoLP_recoveryBounds {n : ℕ}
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
    ∃ F Z : Fin n → Fin n → ℚ,
      solveColumn? (sourceAllowedBool u q) Y q M = some F ∧
      solveCorrection?
        (sourceAllowedBool u q) F
        (correctionBudget F) = some Z ∧
      IsColumnStochasticRat F ∧
      IsColumnStochasticRat Z ∧
      SupportedOnRat
        (fun i g => q g = 0 ∨ 0 < u i g) Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      (∀ i g, Y i g ≤ F i g) ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (F i g : ℝ)|) ≤
        (2 * n : ℝ) *
          (surplusBudget Y q : ℝ) ∧
      (∀ i, (∑ g : Fin n, (q g : ℝ) *
          (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) *
          (Y i g : ℝ)) +
        (M : ℝ) * (selectedDeficit Y q : ℝ) +
        (M : ℝ) * (2 * n : ℝ) *
          (surplusBudget Y q : ℝ)) ∧
      (∀ i, (∑ g : Fin n, (u i g : ℝ) *
          (Y i g : ℝ)) ≤
        (∑ g : Fin n, (u i g : ℝ) *
          (Z i g : ℝ)) +
        (2 * n : ℝ) *
          (surplusBudget Y q : ℝ)) := by
  obtain ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZrows, hZsupport, hmono,
    hpriceF, hcost⟩ :=
    solveTwoLP_of_matching u q Y f M
      hYnonneg hcol hSupport hfInjective hfAllowed
      hq0 hqM hM
  let B : ℝ := (2 * n : ℝ) *
    (surplusBudget Y q : ℝ)
  have hq0r : ∀ g, 0 ≤ (q g : ℝ) := by
    intro g
    exact_mod_cast hq0 g
  have hqMr : ∀ g, (q g : ℝ) ≤ (M : ℝ) := by
    intro g
    exact_mod_cast hqM g
  have hMr : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hpriceFr (i : Fin n) :
      (∑ g : Fin n, (q g : ℝ) * (F i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * (selectedDeficit Y q : ℝ) := by
    exact_mod_cast hpriceF i
  have hpriceZ (i : Fin n) :
      (∑ g : Fin n, (q g : ℝ) * (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * (selectedDeficit Y q : ℝ) +
          (M : ℝ) * B := by
    have hnear := weightedRow_le_add_totalL1
      (fun g => (q g : ℝ))
      (fun a g => (F a g : ℝ))
      (fun a g => (Z a g : ℝ))
      (M : ℝ) B hq0r hqMr hMr hcost i
    linarith [hpriceFr i]
  have hmonoReal : ∀ i g,
      (Y i g : ℝ) ≤ (F i g : ℝ) := by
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
      (fun a g => (F a g : ℝ))
      (fun a g => (Z a g : ℝ)) B
      hu0r hu1r hmonoReal hcost i
  refine ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZsupport, hZrows, hmono,
    hcost, ?_, ?_⟩
  · intro i
    simpa [B, mul_assoc] using hpriceZ i
  · intro i
    simpa [B] using hutility i

end SourceTwoLP
end FairDivision.FE.Hardness
