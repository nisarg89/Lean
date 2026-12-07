import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedGoodsInstanceWriterRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedChoresInstanceWriterRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericPhysicalCategoryList
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericRowIndex
import Mathlib.Tactic

/-!
# Complete public writers from the numerical copied-market arrays

The physical producer has a single finite category array for both
shifted goods and negative chores, plus a repeated integer row-index
array. Once those two arrays are installed, the fixed writers emit
exactly the public instance words for the two corresponding FE
hardness targets. This is the interface for the remaining costed array
producer from the source market word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedPhysicalArrayContract

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- The one shared source-constructed finite category array. -/
def numericCopiedTags
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List ℕ :=
  expandedNumericPhysicalCategoryList
    (n := n) (k := k) (T := T) (d := d) (Q := Q)
    hT (rationalSourceTagArray u)

/-- The one shared row-index array, repeated over all physical items. -/
def numericCopiedRows
    {n k T d Q : ℕ} (hT : 0 < T) : List ℕ :=
  let A := expandedAgentCount n k T
  (copiedCellIndices A (A * Q)).map fun p =>
    expandedNumericRowIndex n k T hT p.1.val

/-- Both public instance words are emitted by fixed programs from the
same represented numerical arrays. -/
theorem twoPhysicalInstanceWriters_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (hk : 0 < k) (hQ : 0 < Q)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (B : ℕ) (tagArray rowArray : String)
    (hcap : 8 * T + 3 < B)
    (hA : expandedAgentCount n k T < B)
    (hM : expandedAgentCount n k T * Q < B)
    (hCells : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (σ : Env)
    (htags : σ.arrs tagArray = numericCopiedTags
      (k := k) (T := T) (d := d) (Q := Q) hT u)
    (hrows : σ.arrs rowArray = numericCopiedRows
      (n := n) (k := k) (d := d) (Q := Q) hT)
    (hTreg : σ.vars "copy.T" = T)
    (hcount : σ.vars "copy.count" =
      expandedAgentCount n k T *
        (expandedAgentCount n k T * Q))
    (hrowReg : σ.vars "table.rows" =
      expandedAgentCount n k T)
    (hcolReg : σ.vars "table.cols" =
      expandedAgentCount n k T * Q) :
    ∃ τGoods τChores : Env,
      Run B
        (ExpandedGoodsInstanceWriterRAM.emitInstance
          tagArray rowArray) σ τGoods
        (40 * (expandedAgentCount n k T).size +
          40 * (expandedAgentCount n k T * Q).size + 54 +
          (56 + 23 * ExpandedTagEntryEmitterRAM.entryRuler T) *
            (expandedAgentCount n k T *
              (expandedAgentCount n k T * Q))) ∧
      τGoods.out = σ.out ++ bitWords
        (expandedCopiedGoodsIntegerWord
          (k := k) (Q := Q) (d := d) hT u) ∧
      Run B
        (ExpandedChoresInstanceWriterRAM.emitInstance
          tagArray rowArray) σ τChores
        (40 * (expandedAgentCount n k T).size +
          40 * (expandedAgentCount n k T * Q).size + 54 +
          (56 + 23 * ExpandedTagEntryEmitterRAM.entryRuler T) *
            (expandedAgentCount n k T *
              (expandedAgentCount n k T * Q))) ∧
      τChores.out = σ.out ++ bitWords
        (expandedCopiedChoresIntegerWord
          (k := k) (Q := Q) (d := d) hT u) := by
  have htagsPublic : σ.arrs tagArray =
      copiedGoodsCategoryList
        (k := k) (T := T) (d := d) (Q := Q) u := by
    rw [htags]
    exact expandedNumericPhysicalCategoryList_eq_goodsTags
      hT hk hQ u hsource
  have hrowsPublic : σ.arrs rowArray =
      copiedGoodsRowIndexList
        (k := k) (d := d) (Q := Q) hT u := by
    rw [hrows]
    exact (copiedGoodsRowIndexList_eq_numeric hT u).symm
  obtain ⟨τGoods, hrunGoods, houtGoods⟩ :=
    (ExpandedGoodsInstanceWriterRAM.emitInstance_spec
      hT u B tagArray rowArray hcap hA hM hCells)
      σ ⟨htagsPublic, hrowsPublic, hTreg, hcount,
        hrowReg, hcolReg⟩
  obtain ⟨τChores, hrunChores, houtChores⟩ :=
    (ExpandedChoresInstanceWriterRAM.emitInstance_spec
      hT u B tagArray rowArray hcap hA hM hCells)
      σ ⟨htagsPublic, hrowsPublic, hTreg, hcount,
        hrowReg, hcolReg⟩
  exact ⟨τGoods, τChores, hrunGoods, houtGoods,
    hrunChores, houtChores⟩

end ExpandedPhysicalArrayContract
end FairDivision.FE.Hardness
