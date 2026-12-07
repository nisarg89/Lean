import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixReducedSound

/-! The original reduced/full prefix-feasibility equivalence, separated
from physical reply-batch construction without changing its statement. -/

set_option autoImplicit false
namespace FairDivision.FE

/-- A reduced-Cramer probe accepts exactly the same sign prefix as
the established full-basis exact rational probe. -/
theorem comparisonPrefixReducedFeasible_eq
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (anchor : Fin n) (R : ℚ)
    (k : ℕ) (s : Fin k → Ordering) :
    (comparisonPrefixReducedMarginSearch
      w anchor R k s).isSome =
        comparisonPrefixMarginFeasible w anchor R k s := by
  have hSome :=
    comparisonPrefixReducedMarginSearch_some_iff
      w anchor R k s
  unfold comparisonPrefixMarginFeasible
  cases hLeft :
      comparisonPrefixReducedMarginSearch w anchor R k s with
  | none =>
      cases hRight :
          comparisonPrefixMarginSearch w anchor R k s with
      | none => simp [hLeft, hRight]
      | some y =>
          have hFalse : False :=
            (hSome.mpr ⟨y, hRight⟩).elim
              (fun x hx => by simp [hLeft] at hx)
          exact False.elim hFalse
  | some x =>
      cases hRight :
          comparisonPrefixMarginSearch w anchor R k s with
      | none =>
          have hFalse : False :=
            (hSome.mp ⟨x, hLeft⟩).elim
              (fun y hy => by simp [hRight] at hy)
          exact False.elim hFalse
      | some y => simp [hLeft, hRight]

end FairDivision.FE
