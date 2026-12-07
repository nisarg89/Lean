import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveExistence
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSignedShift

/-!
# Divisible EF and Pareto existence for signed values

The positive-goods pseudo-market theorem closes the sole premise of the
compiled agentwise-shift reduction for mixed manna.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every additive signed-value instance with at least one agent has an
equal-mass fractional EF and Pareto-optimal allocation. -/
theorem exists_divisibleEFPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ) :
    ∃ x : Fin n → Fin m → ℝ,
      IsEqualMassFractional x ∧ IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  apply exists_divisibleEFPO_of_positive_case
    (fun w hw => exists_positive_divisibleEFPO hn w hw)

end FairDivision.FE
