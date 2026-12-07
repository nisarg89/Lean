import FairDivision.Markets.FiniteAllocations.DivisibleBudgetDemand

/-!
# Cheapest utility-maximizing bundles

The pseudo-market construction selects, among affordable utility-maximizing
bundles, those with least expenditure. This secondary optimization preserves
compactness and convexity. Its closed-graph property is the analytic lemma
in the cited Echenique--Miralles--Zhang proof and remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Affordable utility maximizers with minimum expenditure. -/
def divisibleCheapestDemand (m : ℕ) (q budget : ℝ)
    (v p : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Econlib.Optimization.argmax (-(divisibleBundleUtility p))
    (divisibleBudgetDemand m q budget v p)

theorem divisibleCheapestDemand_nonempty (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (hbudget : 0 ≤ budget)
    (v p : Fin m → ℝ) :
    (divisibleCheapestDemand m q budget v p).Nonempty := by
  exact Econlib.Optimization.argmax_nonempty
    (divisibleBudgetDemand_isCompact m q budget hq v p)
    (divisibleBudgetDemand_nonempty m q budget hq hbudget v p)
    (divisibleBundleUtility_continuous p).neg.continuousOn

theorem divisibleCheapestDemand_isCompact (m : ℕ) (q budget : ℝ)
    (hq : 0 ≤ q) (v p : Fin m → ℝ) :
    IsCompact (divisibleCheapestDemand m q budget v p) := by
  exact Econlib.Optimization.argmax_compact
    (divisibleBudgetDemand_isCompact m q budget hq v p)
    (divisibleBundleUtility_continuous p).neg.continuousOn

theorem divisibleCheapestDemand_convex (m : ℕ) (q budget : ℝ)
    (v p : Fin m → ℝ) :
    Convex ℝ (divisibleCheapestDemand m q budget v p) := by
  exact Econlib.Optimization.argmax_convex
    ((-(divisibleBundleUtility p)).concaveOn
      (divisibleBudgetDemand_convex m q budget v p)).quasiconcaveOn

/-- A selected cheapest bundle also belongs to the utility-maximizing demand
set; this accessor carries the affordable and maximal-utility properties. -/
theorem divisibleCheapestDemand_subset_demand (m : ℕ) (q budget : ℝ)
    (v p : Fin m → ℝ) :
    divisibleCheapestDemand m q budget v p ⊆
      divisibleBudgetDemand m q budget v p := by
  intro z hz
  exact hz.1

end FairDivision.FE
