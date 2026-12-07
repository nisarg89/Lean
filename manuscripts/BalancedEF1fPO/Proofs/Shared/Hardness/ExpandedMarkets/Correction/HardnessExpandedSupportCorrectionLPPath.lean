import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPSolver
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMatchingCorrection
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalMissingFillComplete
import Mathlib.Tactic

/-!
# From the manuscript path bound to the exact LP decoder

The rational supported path theorem supplies a feasible LP witness at
an explicit rational distance budget. The actual LP solver's parsed
word then supplies another rational correction within the same budget.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.Finite
open RationalPathMove
open RationalColumnFill

/-- The exact rational L1 budget supplied by the finite path proof. -/
def correctionBudget {n : ℕ}
    (Y : Fin n → Fin n → ℚ) : ℚ :=
  2 * n * (∑ i : Fin n, rowSurplusRat Y i)

/-- Its real interpretation is the manuscript's bound. -/
theorem correctionBudget_cast {n : ℕ}
    (Y : Fin n → Fin n → ℚ) :
    (correctionBudget Y : ℝ) =
      2 * n *
        (∑ i : Fin n,
          rowSurplus (fun a g => (Y a g : ℝ)) i) := by
  simp [correctionBudget, Rat.cast_sum, rowSurplusRat_cast]

/-- The actual exact LP reply yields a supported rational doubly
stochastic correction whenever the allowed graph has a perfect matching. -/
theorem solveCorrection_of_matching {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (f : Fin n ≃ Fin n)
    (hf : ∀ g, allowed (f g) g = true)
    (Y : Fin n → Fin n → ℚ)
    (hY : IsColumnStochasticRat Y)
    (hSupport : SupportedOnRat
      (fun i g => allowed i g = true) Y) :
    ∃ Z : Fin n → Fin n → ℚ,
      solveCorrection? allowed Y (correctionBudget Y) = some Z ∧
      IsColumnStochasticRat Z ∧
      (∀ i, rowMassRat Z i = 1) ∧
      SupportedOnRat
        (fun i g => allowed i g = true) Z ∧
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Y i g : ℝ)|) ≤
        2 * n *
          (∑ i : Fin n,
            rowSurplus (fun a g => (Y a g : ℝ)) i) := by
  obtain ⟨Z₀, hZ₀, hsupport₀, hrow₀, hcost₀⟩ :=
    exists_supportedMatchingCorrectionRat
      (fun i g => allowed i g = true) f hf
      Y hY hSupport
  have hcostRat :
      (∑ i : Fin n, ∑ g : Fin n,
        |Z₀ i g - Y i g|) ≤ correctionBudget Y := by
    have hreal := hcost₀
    rw [← correctionBudget_cast] at hreal
    exact_mod_cast hreal
  obtain ⟨Z, hwords, hZ, hrows, hsupport,
      hbudget⟩ :=
    solveCorrection_spec allowed Y (correctionBudget Y)
      ⟨Z₀, hZ₀, hrow₀, hsupport₀, hcostRat⟩
  refine ⟨Z, hwords, hZ, hrows, hsupport, ?_⟩
  have hreal :
      (∑ i : Fin n, ∑ g : Fin n,
        |(Z i g : ℝ) - (Y i g : ℝ)|) ≤
        (correctionBudget Y : ℝ) := by
    exact_mod_cast hbudget
  rw [correctionBudget_cast] at hreal
  exact hreal

end SupportCorrectionLP
end FairDivision.FE.Hardness
