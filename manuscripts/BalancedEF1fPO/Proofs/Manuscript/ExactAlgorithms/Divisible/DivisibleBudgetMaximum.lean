import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleBudgetHemicontinuity
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleBudgetUpperHemicontinuity
import FairDivision.Markets.FiniteAllocations.DivisibleBudgetDemand

/-!
# Berge continuity for pseudo-market utility demand

The affordable-row correspondence is compact-valued, nonempty-valued, and
both upper and lower hemicontinuous when budget is positive. Econlib's
formalized Berge maximum theorem then gives continuity of attained utility
and upper hemicontinuity of utility-maximizing demand.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The attained utility value varies continuously with common prices. -/
theorem divisibleBudgetValue_continuous
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 < budget)
    (v : Fin m → ℝ) :
    Continuous (fun p : Fin m → ℝ =>
      Econlib.Optimization.valueFunction (divisibleBundleUtility v)
        (divisibleBudgetRow m q budget p)) := by
  apply Econlib.Optimization.valueFunction_continuous
  · exact (divisibleBundleUtility_continuous v).comp continuous_snd
  · exact divisibleBudgetRow_upperHemicontinuous m q budget hq
  · exact divisibleBudgetRow_lowerHemicontinuous m q budget hq hbudget
  · intro p
    exact divisibleBudgetRow_isCompact m q budget hq p
  · intro p
    exact divisibleBudgetRow_nonempty m q budget hq hbudget.le p

/-- Utility-maximizing demand is upper hemicontinuous in prices. -/
theorem divisibleBudgetDemand_upperHemicontinuous
    (m : ℕ) (q budget : ℝ) (hq : 0 ≤ q) (hbudget : 0 < budget)
    (v : Fin m → ℝ) :
    UpperHemicontinuous (fun p : Fin m → ℝ =>
      divisibleBudgetDemand m q budget v p) := by
  exact Econlib.Optimization.argmax_upperHemicontinuous
    ((divisibleBundleUtility_continuous v).comp continuous_snd)
    (divisibleBudgetRow_upperHemicontinuous m q budget hq)
    (divisibleBudgetRow_lowerHemicontinuous m q budget hq hbudget)
    (fun p => divisibleBudgetRow_isCompact m q budget hq p)
    (fun p => divisibleBudgetRow_nonempty m q budget hq hbudget.le p)

end FairDivision.FE
