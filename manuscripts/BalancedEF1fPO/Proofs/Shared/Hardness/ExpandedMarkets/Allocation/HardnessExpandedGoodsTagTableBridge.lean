import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedGoodsTagTableRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalTableBitstreamBridge
import Mathlib.Tactic

/-!
# Physical category arrays denote the copied-goods valuation word

The writer's two natural arrays are constructed by mapping the paper's
explicit category and row-index functions over row-major physical cells.
This module proves that emitting those arrays produces exactly the
valuation body of the public copied-goods instance. The cost of building
the arrays from the source word remains a separate runtime obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

open LiteralBitEmitterRAM RationalTableWriterRAM
open ExpandedGoodsTagTableRAM

/-- The physical row-major order, retaining both finite indices. -/
def copiedCellIndices (A M : ℕ) : List (Fin A × Fin M) :=
  (List.finRange A).flatMap fun i =>
    (List.finRange M).map fun z => (i, z)

theorem copiedCellIndices_length (A M : ℕ) :
    (copiedCellIndices A M).length = A * M := by
  have hrows : ∀ is : List (Fin A),
      (is.flatMap fun i =>
        (List.finRange M).map fun z => (i, z)).length =
          is.length * M := by
    intro is
    induction is with
    | nil => simp
    | cons i tail ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simpa [copiedCellIndices] using hrows (List.finRange A)

/-- Category tags in precisely the physical public-item order. -/
def copiedGoodsCategoryList
    {n k T d Q : ℕ} (u : Fin n → Fin n → ℚ) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedCopiedEntryCategory (d := d) u p.1 p.2

/-- The row index repeated for each physical item in that row. -/
def copiedGoodsRowIndexList
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedCopiedRowIndex hT p.1

theorem copiedGoodsCategoryList_length
    {n k T d Q : ℕ} (u : Fin n → Fin n → ℚ) :
    (copiedGoodsCategoryList (k := k) (T := T)
      (d := d) (Q := Q) u).length =
        expandedAgentCount n k T *
          (expandedAgentCount n k T * Q) := by
  simp [copiedGoodsCategoryList, copiedCellIndices_length]

theorem copiedGoodsRowIndexList_length
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    (copiedGoodsRowIndexList (k := k) (d := d)
      (Q := Q) hT u).length =
        expandedAgentCount n k T *
          (expandedAgentCount n k T * Q) := by
  simp [copiedGoodsRowIndexList, copiedCellIndices_length]

theorem copiedGoodsCategoryList_bounded
    {n k T d Q : ℕ} (u : Fin n → Fin n → ℚ) :
    ∀ tag ∈ copiedGoodsCategoryList
      (k := k) (T := T) (d := d) (Q := Q) u,
      tag ≤ 2 := by
  intro tag htag
  rcases List.mem_map.mp htag with ⟨p, _, rfl⟩
  exact expandedEntryCategory_le_two _

theorem copiedGoodsRowIndexList_bounded
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    ∀ r ∈ copiedGoodsRowIndexList
      (k := k) (d := d) (Q := Q) hT u,
      r ≤ 2 * T := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
  exact expandedCopiedRowIndex_le_twoT hT p.1

theorem tableBitWords_rowMajor
    {A M : ℕ} (v : Fin A → Fin M → ℚ) :
    tableBitWords (rowMajorRationalEntries v) =
      (copiedCellIndices A M).flatMap fun p =>
        bitWords (FairDivision.FE.rationalEntryBits
          (v p.1 p.2)) := by
  unfold tableBitWords rowMajorRationalEntries
    copiedCellIndices
  simp only [List.flatMap_assoc, List.flatMap_map]

set_option maxHeartbeats 450000 in
/-- The represented category and row arrays describe exactly the
rational values in the public physical copied-goods word. -/
theorem copiedGoodsTagTableWords_eq_publicBody
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    goodsTagTableWords T
      (copiedGoodsCategoryList (k := k) (T := T)
        (d := d) (Q := Q) u)
      (copiedGoodsRowIndexList (k := k)
        (d := d) (Q := Q) hT u)
      (A * (A * Q)) =
        bitWords (FairDivision.FE.rationalTableBits
          (fun i z =>
            (expandedCopiedGoodsIntegerEntry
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
    (expandedCopiedGoodsIntegerEntry (k := k) (Q := Q) (d := d) hT u i z : ℤ)
  change goodsTagTableWords T tags rows (A * (A * Q)) = bitWords (FairDivision.FE.rationalTableBits V)
  have hbody : goodsTagTableWords T tags rows (A * (A * Q)) =
      cells.flatMap (fun p => bitWords (FairDivision.FE.rationalEntryBits (V p.1 p.2))) := by
    unfold goodsTagTableWords
    rw [← hlength, List.take_length, hzip, List.flatMap_map]
    congr 1
    funext p
    dsimp only [V, Function.comp_apply]
    rw [expandedCopiedGoodsIntegerEntry_tagFormula]
    norm_cast
  exact hbody.trans ((tableBitWords_rowMajor V).symm.trans (rowMajorRationalEntries_bitWords V))

end FairDivision.FE.Hardness
