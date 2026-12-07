import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceTwoLPBounds
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPBudget
import Mathlib.Tactic

/-!
# The paper's retained-projection budget for the two-LP decoder

The source projection estimates bound the initial row surplus plus
the positive-price column deficit.  This lemma transfers exactly that
paper budget to the two rational solver replies.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceTwoLP

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill
open SourceColumnLP
open SupportCorrectionLP

/-- Given the manuscript's projection budget, the two actual solver
replies satisfy the final recovery bounds at the same scale. -/
theorem solveTwoLP_paperBudget {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ)
    (Y : Fin n → Fin n → ℚ)
    (f : Fin n → Fin n) (M : ℚ) (E : ℝ)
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
    (hu1 : ∀ i g, u i g ≤ 1)
    (hbudget :
      (∑ i : Fin n,
        rowSurplus
          (fun a g => (Y a g : ℝ)) i) +
      (∑ g ∈ Finset.univ.filter
          (fun g : Fin n => q g ≠ 0),
        columnShortfall
          (fun a h => (Y a h : ℝ)) g) ≤ E) :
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
        (2 * n : ℝ) * E ∧
      (∀ i, (∑ g : Fin n, (q g : ℝ) *
          (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) *
          (Y i g : ℝ)) +
        (M : ℝ) * (selectedDeficit Y q : ℝ) +
        (M : ℝ) * ((2 * n : ℝ) * E)) ∧
      (∀ i, (∑ g : Fin n, (u i g : ℝ) *
          (Y i g : ℝ)) ≤
        (∑ g : Fin n, (u i g : ℝ) *
          (Z i g : ℝ)) +
        (2 * n : ℝ) * E) := by
  obtain ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZsupport, hZrows, hmono,
    hcost, hprice, hutility⟩ :=
    solveTwoLP_recoveryBounds u q Y f M
      hYnonneg hcol hSupport hfInjective hfAllowed
      hq0 hqM hM hu0 hu1
  have hbudget' : (surplusBudget Y q : ℝ) ≤ E := by
    rw [surplusBudget_cast]
    exact hbudget
  have h2n : (0 : ℝ) ≤ 2 * n := by positivity
  have hMreal : (0 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hM
  have hcost' :
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (F i g : ℝ)|) ≤
          (2 * n : ℝ) * E :=
    hcost.trans (mul_le_mul_of_nonneg_left hbudget' h2n)
  have hprice' (i : Fin n) :
      (∑ g : Fin n, (q g : ℝ) * (Z i g : ℝ)) ≤
        (∑ g : Fin n, (q g : ℝ) * (Y i g : ℝ)) +
          (M : ℝ) * (selectedDeficit Y q : ℝ) +
          (M : ℝ) * ((2 * n : ℝ) * E) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbudget' h2n) hMreal
    linarith [hprice i]
  have hutility' (i : Fin n) :
      (∑ g : Fin n, (u i g : ℝ) * (Y i g : ℝ)) ≤
        (∑ g : Fin n, (u i g : ℝ) * (Z i g : ℝ)) +
          (2 * n : ℝ) * E := by
    linarith [hutility i,
      mul_le_mul_of_nonneg_left hbudget' h2n]
  exact ⟨F, Z, hcolumnWord, hcorrectionWord,
    hF, hZ, hZsupport, hZrows, hmono,
    hcost', hprice', hutility'⟩

end SourceTwoLP
end FairDivision.FE.Hardness
