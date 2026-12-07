import BalancedEF1fPO.Proofs.Manuscript.Pricing.Construction.RationalOwnerScoreProgramCorrect
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalIntegerScaling

/-!
# Integer-coefficient form of the compact Pareto test

The input rational table is first cleared by its common positive denominator.
This leaves every constrained-fPO comparison invariant and makes each
owner-score program coefficient integral. The exact search still uses rational
witness coordinates; a polynomial bit-cost theorem is separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Run the compact exact fPO test on the denominator-cleared input table. -/
def ownerScoreIntegerizedSearch {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Option ((Fin n ⊕ Fin n) → ℚ) :=
  ownerScoreProgramSearch (fun i g => (rationalTableNum v i g : ℚ)) A

/-- Clearing the common rational denominator preserves the exact answer of
the executable owner-score fPO test. -/
theorem ownerScoreIntegerizedSearch_correct {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) (hA : IsBalanced A) :
    (ownerScoreIntegerizedSearch v A).isSome = true ↔
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  change (ownerScoreProgramSearch
    (fun i g => (rationalTableNum v i g : ℚ)) A).isSome = true ↔
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A
  have h := ownerScoreProgramSearch_correct hn
    (fun i g => (rationalTableNum v i g : ℚ)) A hA
  have h' :
      (ownerScoreProgramSearch
        (fun i g => (rationalTableNum v i g : ℚ)) A).isSome = true ↔
        IsConstrainedFPO
          (fun i g => (rationalTableNum v i g : ℝ)) A := by
    simpa only [Rat.cast_intCast] using h
  exact h'.trans (rationalTableNum_constrainedFPO_iff v A)

end FairDivision.FE
