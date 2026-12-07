import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ArrangementIncrementalScan
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixMarginHereditary

/-!
# Exact incremental scan of FE comparison prefixes

Instantiate the generic ternary-prefix scan with the concrete positive-margin
LP oracle. The hereditary LP theorem ensures that pruning an infeasible
prefix cannot lose any later accepted face.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The exact Boolean LP test for a prescribed comparison prefix. -/
def comparisonPrefixMarginFeasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) : Bool :=
  (comparisonPrefixMarginSearch v anchor R k s).isSome

/-- Feasibility of the concrete LP oracle is hereditary under taking a
prefix. -/
theorem comparisonPrefixMarginFeasible_init
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin (k + 1) → Ordering)
    (hs : comparisonPrefixMarginFeasible v anchor R (k + 1) s = true) :
    comparisonPrefixMarginFeasible v anchor R k (Fin.init s) = true := by
  cases hsearch : comparisonPrefixMarginSearch v anchor R (k + 1) s with
  | none => simp [comparisonPrefixMarginFeasible, hsearch] at hs
  | some x =>
      obtain ⟨y, hy⟩ :=
        comparisonPrefixMarginSearch_init_mono v anchor R k s x hsearch
      simp [comparisonPrefixMarginFeasible, hy]

/-- The incremental scan retains exactly the prefixes accepted by the
concrete FE strict-margin LP. -/
theorem mem_comparisonPrefixFaceScan_iff
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    s ∈ ternaryPrefixScan (comparisonPrefixMarginFeasible v anchor R) k ↔
      comparisonPrefixMarginFeasible v anchor R k s = true := by
  exact mem_ternaryPrefixScan_iff
    (comparisonPrefixMarginFeasible v anchor R)
    (comparisonPrefixMarginFeasible_init v anchor R) k s

end FairDivision.FE
