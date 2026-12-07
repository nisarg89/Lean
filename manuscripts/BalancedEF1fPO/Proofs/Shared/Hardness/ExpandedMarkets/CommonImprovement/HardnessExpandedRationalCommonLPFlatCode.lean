import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPDescriptor
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPQueryWriter
import Mathlib.Tactic

/-!
# Numeric descriptor of each flat common-gain LP datum

A single row-major cursor determines whether the next rational datum
is a matrix coefficient, right side, or objective coefficient.  The
finite quotient/remainder decoders use the same explicit row and
variable orders as the exact common-gain program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open FairDivision.FE
open FairDivision.Optimization

/-- Four-way descriptor of the `t`th flat common-gain LP datum. -/
def flatCode (A : ℕ)
    (t : Fin (entryCount A)) : ComparisonLaxNumericCode :=
  let r := Fintype.card (CommonLPRow A)
  let s := Fintype.card (CommonLPVar A)
  if hmat : t.val < r * s then
    let k : Fin (r * s) := ⟨t.val, hmat⟩
    matrixCode ((rowEquiv A).symm k.divNat)
      ((varEquiv A).symm k.modNat)
  else if hb : t.val < r * s + r then
    let i : Fin r := ⟨t.val - r * s, by
      have ht := t.isLt
      change t.val < r * s + r + s at ht
      omega⟩
    boundCode ((rowEquiv A).symm i)
  else
    let j : Fin s := ⟨t.val - (r * s + r), by
      have ht := t.isLt
      change t.val < r * s + r + s at ht
      omega⟩
    objectiveCode ((varEquiv A).symm j)

/-- The descriptor interpreter is exactly the next generic Lax flat
program datum, including all row and variable reindexing. -/
theorem flatCode_value {A : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (t : Fin (entryCount A)) :
    comparisonLaxNumericValue (sourceBank w x)
      (flatCode A t) =
        (flatProgramData (program w x))[t.val]'(by
          simpa [entryCount, flatProgramData_length] using t.isLt) := by
  classical
  let r := Fintype.card (CommonLPRow A)
  let s := Fintype.card (CommonLPVar A)
  have hLength : (flatProgramData (program w x)).length = entryCount A := by
    simp only [flatProgramData_length, entryCount]
  let index : Fin (r * s + r + s) := ⟨t.val, by
    change t.val < entryCount A
    exact t.isLt⟩
  have hDatum :
      (flatProgramData (program w x))[t.val]'(by rw [hLength]; exact t.isLt) =
        flatProgramDatum (program w x) index := by
    have h := flatProgramData_getD_eq_datum (program w x) index
    change (flatProgramData (program w x)).getD t.val 0 =
      flatProgramDatum (program w x) index at h
    rw [List.getD_eq_getElem _ 0 (by rw [hLength]; exact t.isLt)] at h
    exact h
  rw [hDatum]
  by_cases hmat : t.val < r * s
  · let k : Fin (r * s) := ⟨t.val, hmat⟩
    have hMeaning := matrixCode_value w x
      ((rowEquiv A).symm k.divNat) ((varEquiv A).symm k.modNat)
    dsimp only [r, s] at hmat
    simpa only [flatCode, flatProgramDatum, index, dif_pos hmat, k, program]
      using hMeaning
  · by_cases hb : t.val < r * s + r
    · have hi : t.val - r * s < r := by omega
      let i : Fin r := ⟨t.val - r * s, hi⟩
      have hMeaning := boundCode_value w x ((rowEquiv A).symm i)
      dsimp only [r, s] at hmat hb
      simpa only [flatCode, flatProgramDatum, index, dif_neg hmat, dif_pos hb,
        i, program] using hMeaning
    · have hj : t.val - (r * s + r) < s := by
        have ht := t.isLt
        change t.val < r * s + r + s at ht
        omega
      let j : Fin s := ⟨t.val - (r * s + r), hj⟩
      have hMeaning := objectiveCode_value w x ((varEquiv A).symm j)
      dsimp only [r, s] at hmat hb
      simpa only [flatCode, flatProgramDatum, index, dif_neg hmat, dif_neg hb,
        j, program] using hMeaning

end RationalCommonLP
end FairDivision.FE.Hardness
