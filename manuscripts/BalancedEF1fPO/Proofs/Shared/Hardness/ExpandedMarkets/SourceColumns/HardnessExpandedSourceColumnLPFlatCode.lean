import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDescriptor
import ArithmeticPrograms.LinearProgramming.LaxFlatProgramDatum
import Mathlib.Tactic

/-!
# Flat rational descriptor for the exact source-column LP

The fixed flat cursor addresses the matrix, bounds, and zero objective
in the shared Lax wire order.  The structured finite row and variable
orders are the physical orders used by the solver program.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open FairDivision.FE
open FairDivision.Optimization

/-- Number of rational datums in one column-completion request. -/
def entryCount (n : ℕ) : ℕ :=
  let rows := Fintype.card (Constraint n)
  let cols := Fintype.card (Variable n)
  rows * cols + rows + cols

/-- Four-way descriptor of one flat datum. -/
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
      have ht : t.val < rows * cols + rows + cols := t.isLt
      omega⟩
    boundCode ((rowEquiv n).symm i)
  else
    let j : Fin cols := ⟨t.val - (rows * cols + rows), by
      have ht : t.val < rows * cols + rows + cols := t.isLt
      omega⟩
    objectiveCode ((varEquiv n).symm j)

/-- The four-way descriptor interprets to the exact solver datum. -/
theorem flatCode_value {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (t : Fin (entryCount n)) :
    comparisonLaxNumericValue (sourceBank Y q M)
      (flatCode allowed t) =
        (flatProgramData (program allowed Y q M))[t.val]'(by
          simpa [entryCount, flatProgramData_length] using t.isLt) := by
  classical
  let rows := Fintype.card (Constraint n)
  let cols := Fintype.card (Variable n)
  have length : (flatProgramData (program allowed Y q M)).length = entryCount n := by
    simp only [flatProgramData_length, entryCount]
  let i : Fin (rows * cols + rows + cols) := ⟨t.val,t.isLt⟩
  have datum :
      (flatProgramData (program allowed Y q M))[t.val]'(by rw [length]; exact t.isLt) =
        flatProgramDatum (program allowed Y q M) i := by
    have h := flatProgramData_getD_eq_datum (program allowed Y q M) i
    change (flatProgramData (program allowed Y q M)).getD t.val 0 = _ at h
    rw [List.getD_eq_getElem _ 0 (by rw [length]; exact t.isLt)] at h
    exact h
  rw [datum]
  by_cases matrixIndex :
      t.val < Fintype.card (Constraint n) * Fintype.card (Variable n)
  · let k : Fin (rows * cols) := ⟨t.val,matrixIndex⟩
    have meaning := matrixCode_value allowed Y q M
      ((rowEquiv n).symm k.divNat) ((varEquiv n).symm k.modNat)
    simpa only [flatCode, flatProgramDatum, i, dite_eq_left matrixIndex, k, program] using meaning
  · by_cases boundIndex :
        t.val < Fintype.card (Constraint n) * Fintype.card (Variable n) +
          Fintype.card (Constraint n)
    · have lower : rows * cols ≤ t.val := Nat.le_of_not_gt matrixIndex
      have upper : t.val < rows * cols + rows := boundIndex
      let j : Fin rows := ⟨t.val - rows * cols,by omega⟩
      have meaning := boundCode_value Y q M ((rowEquiv n).symm j)
      simpa only [flatCode, flatProgramDatum, i, dite_eq_right matrixIndex, dite_eq_left boundIndex, j, program]
        using meaning
    · have lower : rows * cols + rows ≤ t.val := Nat.le_of_not_gt boundIndex
      have limit : t.val < rows * cols + rows + cols := t.isLt
      let j : Fin cols := ⟨t.val - (rows * cols + rows), by omega⟩
      have meaning := objectiveCode_value Y q M ((varEquiv n).symm j)
      simpa only [flatCode, flatProgramDatum, i, dite_eq_right matrixIndex, dite_eq_right boundIndex, j, program]
        using meaning

end SourceColumnLP
end FairDivision.FE.Hardness
