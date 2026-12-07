import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPDescriptor
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum
import Mathlib.Tactic

/-!
# Flat rational descriptor for the correction LP

The exact Lax program wire order is matrix rows, right side, and
objective.  Each slot is classified by the correction-LP descriptor
and interpreted against the completed-matrix source bank.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open FairDivision.FE
open FairDivision.Optimization

/-- The number of rational datums in the correction-LP request. -/
def entryCount (n : ℕ) : ℕ :=
  let rows := Fintype.card (Constraint n)
  let cols := Fintype.card (Variable n)
  rows * cols + rows + cols

/-- Four-way code for the datum at one flat cursor. -/
def flatCode {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (t : Fin (entryCount n)) : ComparisonLaxNumericCode :=
  let rows := Fintype.card (Constraint n)
  let cols := Fintype.card (Variable n)
  if hmat : t.val < rows * cols then
    let k : Fin (rows * cols) := ⟨t.val, hmat⟩
    matrixCode allowed
      ((rowEquiv n).symm k.divNat)
      ((varEquiv n).symm k.modNat)
  else if hb : t.val < rows * cols + rows then
    let i : Fin rows := ⟨t.val - rows * cols, by
      have ht := t.isLt
      change t.val < rows * cols + rows + cols at ht
      omega⟩
    boundCode ((rowEquiv n).symm i)
  else
    let j : Fin cols := ⟨t.val - (rows * cols + rows), by
      have ht := t.isLt
      change t.val < rows * cols + rows + cols at ht
      omega⟩
    objectiveCode ((varEquiv n).symm j)

/-- The numeric descriptor gives the exact rational wire datum. -/
theorem flatCode_value {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (t : Fin (entryCount n)) :
    comparisonLaxNumericValue (sourceBank Y budget)
      (flatCode allowed t) =
        (flatProgramData (program allowed Y budget))[t.val]'(by
          simpa [entryCount, flatProgramData_length] using t.isLt) := by
  classical
  let rows := Fintype.card (Constraint n)
  let cols := Fintype.card (Variable n)
  have length : (flatProgramData (program allowed Y budget)).length = entryCount n := by
    simp only [flatProgramData_length, entryCount]
  let i : Fin (rows * cols + rows + cols) := ⟨t.val,t.isLt⟩
  have datum :
      (flatProgramData (program allowed Y budget))[t.val]'(by rw [length]; exact t.isLt) =
        flatProgramDatum (program allowed Y budget) i := by
    have h := flatProgramData_getD_eq_datum (program allowed Y budget) i
    change (flatProgramData (program allowed Y budget)).getD t.val 0 = _ at h
    rw [List.getD_eq_getElem _ 0 (by rw [length]; exact t.isLt)] at h
    exact h
  rw [datum]
  by_cases matrixIndex :
      t.val < Fintype.card (Constraint n) * Fintype.card (Variable n)
  · let k : Fin (rows * cols) := ⟨t.val,matrixIndex⟩
    have meaning := matrixCode_value allowed Y budget
      ((rowEquiv n).symm k.divNat) ((varEquiv n).symm k.modNat)
    simpa only [flatCode, flatProgramDatum, i, dite_eq_left matrixIndex, k, program] using meaning
  · by_cases boundIndex :
        t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) +
          Fintype.card (Constraint n)
    · have lower : rows * cols ≤ t.val := Nat.le_of_not_gt matrixIndex
      have upper : t.val < rows * cols + rows := boundIndex
      let j : Fin rows := ⟨t.val - rows * cols,by omega⟩
      have meaning := boundCode_value Y budget ((rowEquiv n).symm j)
      simpa only [flatCode, flatProgramDatum, i, dite_eq_right matrixIndex, dite_eq_left boundIndex, j, program]
        using meaning
    · have lower : rows * cols + rows ≤ t.val := Nat.le_of_not_gt boundIndex
      have limit : t.val < rows * cols + rows + cols := t.isLt
      let j : Fin cols := ⟨t.val - (rows * cols + rows), by omega⟩
      have meaning := objectiveCode_value Y budget ((varEquiv n).symm j)
      simpa only [flatCode, flatProgramDatum, i, dite_eq_right matrixIndex, dite_eq_right boundIndex, j, program]
        using meaning

end SupportCorrectionLP
end FairDivision.FE.Hardness
