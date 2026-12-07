import FairDivision.Markets.FiniteAllocations.DivisibleBudgetRow
import Econlib.Optimization.MaximumTheorem
import FairDivision.Definitions

/-!
# Utility-maximizing finite pseudo-market demand

For positive additive goods, the budget-feasible row set is compact,
nonempty, and convex. Linear utility therefore attains a maximum, and the
set of utility maximizers is compact and convex. Continuity of this demand
correspondence as prices vary is a separate later obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Utility is the finite linear combination of singleton values. -/
def divisibleBundleUtility {m : ℕ} (v : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  Fintype.linearCombination ℝ v

/-- The linear-map utility agrees with the manuscript additive utility. -/
theorem divisibleBundleUtility_eq_fractionalValue {n m : ℕ}
    (v x : Fin n → Fin m → ℝ) (i : Fin n) :
    divisibleBundleUtility (v i) (x i) = fractionalValue v x i := by
  simp [divisibleBundleUtility, Fintype.linearCombination_apply,
    fractionalValue, smul_eq_mul]

/-- The same linear form represents expenditure when coefficients are prices. -/
theorem divisibleBundleUtility_eq_cost {m : ℕ}
    (p z : Fin m → ℝ) :
    divisibleBundleUtility p z = divisibleBundleCost p z := by
  simp [divisibleBundleUtility, Fintype.linearCombination_apply,
    divisibleBundleCost, smul_eq_mul, mul_comm]

/-- Budget-feasible utility maximizers for one agent. -/
def divisibleBudgetDemand (m : ℕ) (q budget : ℝ)
    (v p : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Econlib.Optimization.argmax (divisibleBundleUtility v)
    (divisibleBudgetRow m q budget p)

theorem divisibleBundleUtility_continuous {m : ℕ} (v : Fin m → ℝ) :
    Continuous (divisibleBundleUtility v) := by
  convert divisibleBundleCost_continuous v using 1
  funext z
  simp [divisibleBundleUtility, Fintype.linearCombination_apply,
    divisibleBundleCost, smul_eq_mul, mul_comm]

theorem divisibleBudgetDemand_nonempty (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 ≤ budget)
    (v p : Fin m → ℝ) :
    (divisibleBudgetDemand m q budget v p).Nonempty := by
  exact Econlib.Optimization.argmax_nonempty
    (divisibleBudgetRow_isCompact m q budget hq p)
    (divisibleBudgetRow_nonempty m q budget hq hbudget p)
    (divisibleBundleUtility_continuous v).continuousOn

theorem divisibleBudgetDemand_isCompact (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (v p : Fin m → ℝ) :
    IsCompact (divisibleBudgetDemand m q budget v p) := by
  exact Econlib.Optimization.argmax_compact
    (divisibleBudgetRow_isCompact m q budget hq p)
    (divisibleBundleUtility_continuous v).continuousOn

theorem divisibleBudgetDemand_convex (m : ℕ) (q budget : ℝ)
    (v p : Fin m → ℝ) :
    Convex ℝ (divisibleBudgetDemand m q budget v p) := by
  exact Econlib.Optimization.argmax_convex
    ((divisibleBundleUtility v).concaveOn
      (divisibleBudgetRow_convex m q budget p)).quasiconcaveOn

end FairDivision.FE
