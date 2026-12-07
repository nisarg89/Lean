import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPIndex
import ArithmeticPrograms.LinearProgramming.LaxProgramFlatDataHeight
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Rational height of the source correction LP

The matrix is ternary.  The right side consists of ternary literals,
the completed source allocation, and its total correction budget.  A
single coordinate-height bound therefore controls the entire exact
LP request.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- A common positive height for every correction datum. -/
def queryHeight (H K : ℕ) : ℕ := max H K + 1

private theorem literal_height (H K : ℕ) :
    Height (0 : ℚ) (queryHeight H K) ∧
    Height (1 : ℚ) (queryHeight H K) ∧
    Height (-1 : ℚ) (queryHeight H K) := by
  have hzero : Height (0 : ℚ) (queryHeight H K) :=
    height_mono 0 height_zero (by
      dsimp [queryHeight]
      omega)
  have hone : Height (1 : ℚ) (queryHeight H K) :=
    height_nat 1 (queryHeight H K)
      (by dsimp [queryHeight]; omega)
      (by dsimp [queryHeight]; omega)
  exact ⟨hzero, hone,
    height_neg 1 (queryHeight H K) hone⟩

/-- All coefficients are literal zero, one, or minus one. -/
theorem matrix_height {n H K : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (r : Constraint n) (v : Variable n) :
    Height (matrix allowed r v) (queryHeight H K) := by
  obtain ⟨hzero, hone, hminus⟩ := literal_height H K
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      cases v with
      | inl ig =>
          rcases ig with ⟨i, g⟩
          simp only [matrix, zCoefficient]
          split_ifs <;> assumption
      | inr ig =>
          simpa [matrix, slackCoefficient] using hzero
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ab, t⟩
          rcases ab with ⟨a, b⟩
          cases v with
          | inl ig =>
              rcases ig with ⟨i, g⟩
              simp only [matrix, zCoefficient]
              split_ifs <;> assumption
          | inr ig =>
              rcases ig with ⟨i, g⟩
              simp only [matrix, slackCoefficient]
              split_ifs <;> assumption
      | inr one =>
          cases v with
          | inl ig =>
              simpa [matrix, zCoefficient] using hzero
          | inr ig =>
              simpa [matrix, slackCoefficient] using hone

/-- The source matrix and budget bound every right-side datum. -/
theorem bound_height {n H K : ℕ}
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (hY : ∀ i g, Height (Y i g) H)
    (hbudget : Height budget K)
    (r : Constraint n) :
    Height (bound Y budget r) (queryHeight H K) := by
  obtain ⟨hzero, hone, hminus⟩ := literal_height H K
  cases r with
  | inl kt =>
      rcases kt with ⟨k, t⟩
      simp only [bound]
      split_ifs <;> assumption
  | inr row =>
      cases row with
      | inl entry =>
          rcases entry with ⟨ig, t⟩
          rcases ig with ⟨i, g⟩
          have hpos : Height (Y i g) (queryHeight H K) :=
            height_mono (Y i g) (hY i g)
              (by dsimp [queryHeight]; omega)
          have hneg := height_neg (Y i g)
            (queryHeight H K) hpos
          simp only [bound]
          split_ifs <;> assumption
      | inr one =>
          simpa [bound] using
            height_mono budget hbudget
              (by dsimp [queryHeight]; omega)

/-- Every flat rational datum meets the generic Lax writer premise. -/
theorem program_height {n H K : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (hY : ∀ i g, Height (Y i g) H)
    (hbudget : Height budget K) :
    ∀ q ∈ flatProgramData (program allowed Y budget),
      Height q (queryHeight H K) := by
  apply flatProgramData_height
  · intro i j
    let r := (rowEquiv n).symm i
    let v := (varEquiv n).symm j
    simpa [program] using
      matrix_height (H := H) (K := K) allowed r v
  · intro i
    let r := (rowEquiv n).symm i
    simpa [program] using
      bound_height Y budget hY hbudget r
  · intro j
    simpa [program] using (literal_height H K).1

end SupportCorrectionLP
end FairDivision.FE.Hardness
