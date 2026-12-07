import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedGoodsTagTableBridge
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedChoresTagTableRAM
import Mathlib.Tactic

/-!
# Physical category arrays denote the copied-chores valuation word

The goods and chores encodings use the same finite category and row-index
arrays. The chore entry writer turns each category into the manuscript's
negative integer chore utility. This module identifies the emitted body
with the public copied-chores rational-table encoding.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM RationalTableWriterRAM
open ExpandedChoresTagTableRAM

set_option maxHeartbeats 450000 in
/-- The represented finite arrays describe the exact public physical
copied-chores table body, in row-major order. -/
theorem copiedChoresTagTableWords_eq_publicBody
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    choresTagTableWords T
      (copiedGoodsCategoryList (k := k) (T := T)
        (d := d) (Q := Q) u)
      (copiedGoodsRowIndexList (k := k)
        (d := d) (Q := Q) hT u)
      (A * (A * Q)) =
        bitWords (FairDivision.FE.rationalTableBits
          (fun i z =>
            (expandedCopiedChoresIntegerEntry
              (k := k) (Q := Q) (d := d) hT u i z : ℚ))) := by
  let A := expandedAgentCount n k T
  let cells := copiedCellIndices A (A * Q)
  let tags := copiedGoodsCategoryList
    (k := k) (T := T) (d := d) (Q := Q) u
  let rows := copiedGoodsRowIndexList
    (k := k) (d := d) (Q := Q) hT u
  have hzip : List.zip tags rows =
      cells.map (fun p =>
        (expandedCopiedEntryCategory (d := d) u p.1 p.2,
          expandedCopiedRowIndex hT p.1)) := by
    simp [tags, rows, cells, A,
      copiedGoodsCategoryList, copiedGoodsRowIndexList,
      List.zip_map']
  have hlength : (List.zip tags rows).length =
      A * (A * Q) := by
    rw [hzip, List.length_map]
    exact copiedCellIndices_length A (A * Q)
  let V : Fin A → Fin (A * Q) → ℚ := fun i z =>
    (expandedCopiedChoresIntegerEntry (k := k) (Q := Q) (d := d) hT u i z : ℤ)
  change choresTagTableWords T tags rows (A * (A * Q)) = bitWords (FairDivision.FE.rationalTableBits V)
  have hbody : choresTagTableWords T tags rows (A * (A * Q)) =
      cells.flatMap (fun p => bitWords (FairDivision.FE.rationalEntryBits (V p.1 p.2))) := by
    unfold choresTagTableWords
    rw [← hlength, List.take_length, hzip, List.flatMap_map]
    congr 1
    funext p
    dsimp only [V, Function.comp_apply]
    rw [expandedCopiedChoresIntegerEntry_tagFormula]
    norm_cast
  exact hbody.trans ((tableBitWords_rowMajor V).symm.trans (rowMajorRationalEntries_bitWords V))

end FairDivision.FE.Hardness
