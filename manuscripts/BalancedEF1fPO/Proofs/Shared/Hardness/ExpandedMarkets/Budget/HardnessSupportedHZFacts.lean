import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessSupportedCompletion
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Restricted-HZ facts from supported source transportation

The quantitative transportation endpoint supplies a nonnegative unit
column matrix with unit rows on the allowed source graph. These are the
matching and exact zero-value-expenditure clauses of the restricted-HZ
source relation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open FairDivision.Finite

/-- A nonnegative unit-column matrix with unit rows is exactly a
fractional matching allocation in the source market. -/
theorem matchingFractional_of_columnStochastic_rowOne {n : ℕ}
    (Z : Fin n → Fin n → ℝ)
    (hZ : IsColumnStochastic Z)
    (hrow : ∀ i, rowMass Z i = 1) :
    IsMatchingFractional Z := by
  refine ⟨hZ.1, ?_, hZ.2⟩
  intro i
  exact hrow i

/-- Support on zero-price or strictly positive-value pairs enforces
exactly zero spending on all zero-value goods. -/
theorem noZeroValueExpenditure_of_supportedAllowed {n : ℕ}
    (u Z : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (hSupport : SupportedOn (fun i g =>
      q g = 0 ∨ 0 < u i g) Z) :
    NoZeroValueExpenditure u Z q := by
  classical
  intro i
  apply Finset.sum_eq_zero
  intro g hg
  have hu : u i g = 0 := (Finset.mem_filter.mp hg).2
  by_cases hz : Z i g = 0
  · simp [hz]
  · rcases hSupport i g hz with hq | hpositive
    · simp [hq]
    · have : False := by simpa [hu] using hpositive
      exact this.elim

end FairDivision.FE.Hardness
