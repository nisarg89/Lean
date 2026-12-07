import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketFinSumList
import Mathlib.Tactic

/-!
# Row-major expansion of short market descriptor arrays

The fixed tag selector reads five arrays indexed by a flat cell
number.  Buyer fields repeat for every good column, and good fields
repeat for every buyer row.  These identities give the exact quotient
and remainder address read by the costed expansion pass.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketRectangularWordIndex

/-- A buyer field repeats for every column. -/
def rowWords (row : List ℕ) (columns : ℕ) : List ℕ :=
  row.flatMap (fun word => List.replicate columns word)

/-- A good field repeats once per row. -/
def columnWords (rows : ℕ) (column : List ℕ) : List ℕ :=
  (List.replicate rows column).flatten

theorem rowWords_length (row : List ℕ)
    (columns : ℕ) :
    (rowWords row columns).length =
      row.length * columns := by
  simp [rowWords, List.length_flatMap]

theorem columnWords_length (rows : ℕ)
    (column : List ℕ) :
    (columnWords rows column).length =
      rows * column.length := by
  simp [columnWords]

/-- `finProdFinEquiv` is the flat row-major index used by the writer. -/
theorem rowWords_eq_ofFn (row : List ℕ)
    (columns : ℕ) :
    rowWords row columns =
      List.ofFn (fun k : Fin (row.length * columns) =>
        row[((finProdFinEquiv.symm k).1).val]'(by
          exact (finProdFinEquiv.symm k).1.isLt)) := by
  rw [MarketFinSumList.ofFn_finProdFinEquiv
    (f := fun ab : Fin row.length × Fin columns =>
      row[ab.1.val]'ab.1.isLt)]
  unfold rowWords
  rw [List.flatMap_def,←List.ofFn_getElem_eq_map row (fun word => List.replicate columns word)]
  apply congrArg List.flatten
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext i
  exact (List.ofFn_const columns row[i.val]).symm

/-- The column field is selected by the flat address's remainder. -/
theorem columnWords_eq_ofFn (rows : ℕ)
    (column : List ℕ) :
    columnWords rows column =
      List.ofFn (fun k : Fin (rows * column.length) =>
        column[((finProdFinEquiv.symm k).2).val]'(by
          exact (finProdFinEquiv.symm k).2.isLt)) := by
  rw [MarketFinSumList.ofFn_finProdFinEquiv
    (f := fun ab : Fin rows × Fin column.length =>
      column[ab.2.val]'ab.2.isLt)]
  simp only [columnWords, List.flatMap_def, List.finRange,
    List.map_ofFn, Function.comp_def, List.ofFn_getElem,
    List.ofFn_const]

theorem rowWords_getD (row : List ℕ)
    (columns i : ℕ)
    (hi : i < row.length * columns) :
    (rowWords row columns).getD i 0 =
      row.getD (i / columns) 0 := by
  rw [rowWords_eq_ofFn]
  have hcolumns : 0 < columns := by
    by_contra h
    have hz : columns = 0 := by omega
    simp [hz] at hi
  have hrow : i / columns < row.length := by
    exact (Nat.div_lt_iff_lt_mul hcolumns).2 hi
  rw [List.getD_eq_getElem _ _ (by
    simpa using hi)]
  rw [List.getD_eq_getElem row 0 hrow]
  simp [finProdFinEquiv, Fin.divNat]

theorem columnWords_getD (rows : ℕ)
    (column : List ℕ) (i : ℕ)
    (hi : i < rows * column.length) :
    (columnWords rows column).getD i 0 =
      column.getD (i % column.length) 0 := by
  rw [columnWords_eq_ofFn]
  have hcolumns : 0 < column.length := by
    by_contra h
    have hz : column.length = 0 := by omega
    simp [hz] at hi
  have hcol : i % column.length < column.length :=
    Nat.mod_lt _ hcolumns
  rw [List.getD_eq_getElem _ _ (by
    simpa using hi)]
  rw [List.getD_eq_getElem column 0 hcol]
  simp [finProdFinEquiv, Fin.modNat]

end MarketRectangularWordIndex
end FairDivision.FE.Hardness
