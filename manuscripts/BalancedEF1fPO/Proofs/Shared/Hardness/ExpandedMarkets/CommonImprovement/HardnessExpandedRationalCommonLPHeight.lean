import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPIndex
import ArithmeticPrograms.LinearProgramming.LaxProgramFlatDataHeight
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Exact rational word bounds for the common-gain LP

The matrix uses only zero, one, and an input utility.  Its right side
also contains one buyer's dot product of input utilities and allocation
entries.  The generic rational sum bound gives a finite uniform height
for every flat LP datum, ready for the costed Lax query writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization

/-- A common coordinate height for the rational LP query. -/
def queryHeight (A H : ℕ) : ℕ :=
  max H ((2 * (H * H)) ^ A) + 1

/-- Every buyer's incumbent utility is a sum of `A` products. -/
theorem ownUtility_height {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H)
    (i : Fin A) :
    Height (ownUtility w x i)
      ((2 * (H * H)) ^ A) := by
  unfold ownUtility
  simpa using height_sum Finset.univ
    (fun g : Fin A => w i g * x i g)
    (H * H)
    (by
      intro g _
      exact height_mul (w i g) (x i g) H H
        (hw i g) (hx i g))

/-- The exact common LP matrix has uniformly bounded rational
coordinates. -/
theorem coefficient_height {A H : ℕ}
    (w : Fin A → Fin A → ℚ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (r : CommonLPRow A) (v : CommonLPVar A) :
    Height (coefficient w r v) (queryHeight A H) := by
  have hzero : Height (0 : ℚ) (queryHeight A H) :=
    height_mono 0 height_zero (by
      dsimp [queryHeight]
      omega)
  have hone : Height (1 : ℚ) (queryHeight A H) :=
    height_nat 1 (queryHeight A H)
      (by dsimp [queryHeight]; omega)
      (by dsimp [queryHeight]; omega)
  have hminus : Height (-1 : ℚ) (queryHeight A H) :=
    height_neg 1 (queryHeight A H) hone
  cases r with
  | inl row =>
      cases row with
      | inl i =>
          cases v with
          | inl jg =>
              rcases jg with ⟨j, g⟩
              by_cases hij : i = j
              · simpa [coefficient, hij] using hone
              · simpa [coefficient, hij] using hzero
          | inr flag =>
              simpa [coefficient] using hzero
      | inr g =>
          cases v with
          | inl jh =>
              rcases jh with ⟨j, h⟩
              by_cases hgh : g = h
              · simpa [coefficient, hgh] using hone
              · simpa [coefficient, hgh] using hzero
          | inr flag =>
              simpa [coefficient] using hzero
  | inr i =>
      cases v with
      | inl jg =>
          rcases jg with ⟨j, g⟩
          by_cases hij : i = j
          · have hneg := height_neg (w i g) H (hw i g)
            simpa [coefficient, hij] using
              height_mono (-w i g) hneg (by
                dsimp [queryHeight]
                omega)
          · simpa [coefficient, hij] using hzero
      | inr flag =>
          cases flag
          · simpa [coefficient] using hminus
          · simpa [coefficient] using hone

/-- Every matrix, bound, and objective datum in the exact common LP
fits a common rational height. -/
theorem program_height {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H) :
    ∀ q ∈ flatProgramData (program w x),
      Height q (queryHeight A H) := by
  have hQueryOne : 1 ≤ queryHeight A H := by
    dsimp [queryHeight]
    omega
  have hQueryPower : (2 * (H * H)) ^ A ≤ queryHeight A H := by
    dsimp [queryHeight]
    omega
  have hzero : Height (0 : ℚ) (queryHeight A H) :=
    height_mono 0 height_zero hQueryOne
  have hone : Height (1 : ℚ) (queryHeight A H) :=
    height_nat 1 (queryHeight A H) hQueryOne hQueryOne
  apply flatProgramData_height
  · intro i j
    let r := (rowEquiv A).symm i
    let v := (varEquiv A).symm j
    simpa [program] using
      coefficient_height w hH hw r v
  · intro i
    change Height (bound w x ((rowEquiv A).symm i)) (queryHeight A H)
    cases hr : (rowEquiv A).symm i with
    | inl row =>
        simpa only [bound] using hone
    | inr a =>
        have hu := ownUtility_height w x hw hx a
        have hneg := height_neg (ownUtility w x a)
          ((2 * (H * H)) ^ A) hu
        simpa only [bound] using
          height_mono (-ownUtility w x a) hneg hQueryPower
  · intro j
    change Height (objective ((varEquiv A).symm j)) (queryHeight A H)
    cases hv : (varEquiv A).symm j with
    | inl ig =>
        simpa only [objective] using hzero
    | inr flag =>
        cases flag
        · simpa only [objective] using
            height_neg 1 (queryHeight A H) hone
        · simpa only [objective] using hone

end RationalCommonLP
end FairDivision.FE.Hardness
