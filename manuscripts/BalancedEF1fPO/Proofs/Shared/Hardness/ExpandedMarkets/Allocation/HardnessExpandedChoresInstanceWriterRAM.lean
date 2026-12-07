import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedChoresTagTableBridge
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import Mathlib.Tactic

/-!
# Public copied-chores instance writer from physical category arrays

This fixed program emits both dimension headers followed by the exact
copied-chores valuation table. Its input arrays contain the finite
category and row-index tags defined from the expanded source market.
The remaining upstream runtime obligation is to compute those arrays
from the restricted-HZ input word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedChoresInstanceWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM ExpandedTagEntryEmitterRAM ExpandedChoresTagTableRAM

/-- Fixed public writer: two headers and one counted cell loop. -/
def emitInstance (tagArray rowArray : String) : Com :=
  .seq (.assign "hdr.v" (.var "table.rows"))
    (.seq NatHeaderWriterRAM.emitNatHeader
      (.seq (.assign "hdr.v" (.var "table.cols"))
        (.seq NatHeaderWriterRAM.emitNatHeader
          (emitPrefix tagArray rowArray))))

/-- Exact output and explicit instruction cost for the complete public
copied-chores instance, assuming its finite tag arrays are installed. -/
theorem emitInstance_spec
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (B : ℕ) (tagArray rowArray : String)
    (hcap : 8 * T + 3 < B)
    (hA : expandedAgentCount n k T < B)
    (hM : expandedAgentCount n k T * Q < B)
    (hCells : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B) :
    let A := expandedAgentCount n k T
    let N := A * (A * Q)
    Spec B
      (fun σ =>
        σ.arrs tagArray = copiedGoodsCategoryList
          (k := k) (T := T) (d := d) (Q := Q) u ∧
        σ.arrs rowArray = copiedGoodsRowIndexList
          (k := k) (d := d) (Q := Q) hT u ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.count" = N ∧
        σ.vars "table.rows" = A ∧
        σ.vars "table.cols" = A * Q)
      (emitInstance tagArray rowArray)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (expandedCopiedChoresIntegerWord
            (k := k) (Q := Q) (d := d) hT u))
      (40 * A.size + 40 * (A * Q).size + 54 +
        (56 + 23 * entryRuler T) * N) := by
  dsimp only
  let A := expandedAgentCount n k T
  let N := A * (A * Q)
  let tags := copiedGoodsCategoryList
    (k := k) (T := T) (d := d) (Q := Q) u
  let rows := copiedGoodsRowIndexList
    (k := k) (d := d) (Q := Q) hT u
  intro σ ⟨harrTags, harrRows, hTreg, hcount,
    hrowsReg, hcolsReg⟩
  have hrowEval : (Expr.var "table.rows").evalB B σ =
      some A := by
    simpa only [hrowsReg] using
      (evalB_var (B := B) (σ := σ) (x := "table.rows")
        (by simpa only [hrowsReg] using hA))
  let υ := σ.setVar "hdr.v" A
  have hrFirstLoad : Run B
      (.assign "hdr.v" (.var "table.rows")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hrowEval
  obtain ⟨θ, hrFirstHeader, houtFirst⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B A
      (by omega : 2 < B) hA υ (by simp [υ])
  have hθcols : θ.vars "table.cols" = A * Q := by
    rw [hrFirstHeader.frame_var "table.cols" (by decide)]
    simpa [υ] using hcolsReg
  have hθtags : θ.arrs tagArray = tags := by
    rw [hrFirstHeader.frame_arr tagArray (by change tagArray ∉ ([] : List String); simp)]
    simpa [υ] using harrTags
  have hθrows : θ.arrs rowArray = rows := by
    rw [hrFirstHeader.frame_arr rowArray (by change rowArray ∉ ([] : List String); simp)]
    simpa [υ] using harrRows
  have hθT : θ.vars "copy.T" = T := by
    rw [hrFirstHeader.frame_var "copy.T" (by decide)]
    simpa [υ] using hTreg
  have hθcount : θ.vars "copy.count" = N := by
    rw [hrFirstHeader.frame_var "copy.count" (by decide)]
    simpa [υ] using hcount
  have hcolEval : (Expr.var "table.cols").evalB B θ =
      some (A * Q) := by
    simpa only [hθcols] using
      (evalB_var (B := B) (σ := θ) (x := "table.cols")
        (by simpa only [hθcols] using hM))
  let κ := θ.setVar "hdr.v" (A * Q)
  have hrSecondLoad : Run B
      (.assign "hdr.v" (.var "table.cols")) θ κ 2 := by
    simpa [κ, Expr.size] using Run.assign hcolEval
  obtain ⟨afterHeaders, hrSecondHeader, houtSecond⟩ :=
    NatHeaderWriterRAM.emitNatHeader_spec B (A * Q)
      (by omega : 2 < B) hM κ (by simp [κ])
  have hHeaderstags : afterHeaders.arrs tagArray = tags := by
    rw [hrSecondHeader.frame_arr tagArray (by change tagArray ∉ ([] : List String); simp)]
    simpa [κ] using hθtags
  have hHeadersrows : afterHeaders.arrs rowArray = rows := by
    rw [hrSecondHeader.frame_arr rowArray (by change rowArray ∉ ([] : List String); simp)]
    simpa [κ] using hθrows
  have hHeadersT : afterHeaders.vars "copy.T" = T := by
    rw [hrSecondHeader.frame_var "copy.T" (by decide)]
    simpa [κ] using hθT
  have hHeaderscount : afterHeaders.vars "copy.count" = N := by
    rw [hrSecondHeader.frame_var "copy.count" (by decide)]
    simpa [κ] using hθcount
  obtain ⟨τ, hrBody, houtBody, _, _, _, _⟩ :=
    emitPrefix_spec B T N tagArray rowArray
      tags rows hcap hT hCells
      (by simpa [N, tags] using
        (le_of_eq (copiedGoodsCategoryList_length
          (k := k) (T := T) (d := d) (Q := Q) u).symm))
      (by simpa [N, rows] using
        (le_of_eq (copiedGoodsRowIndexList_length
          (k := k) (d := d) (Q := Q) hT u).symm))
      (copiedGoodsCategoryList_bounded
        (k := k) (T := T) (d := d) (Q := Q) u)
      (copiedGoodsRowIndexList_bounded
        (k := k) (d := d) (Q := Q) hT u)
      afterHeaders ⟨hHeaderstags, hHeadersrows, hHeadersT, hHeaderscount⟩
  have htable : choresTagTableWords T tags rows N =
      bitWords (FairDivision.FE.rationalTableBits
        (fun i z =>
          (expandedCopiedChoresIntegerEntry
            (k := k) (Q := Q) (d := d) hT u i z : ℚ))) := by
    simpa [tags, rows, N, A] using
      copiedChoresTagTableWords_eq_publicBody
        (k := k) (Q := Q) (d := d) hT u
  refine ⟨τ, ?_, ?_⟩
  · simpa [emitInstance] using
      (hrFirstLoad.seq (hrFirstHeader.seq
        (hrSecondLoad.seq (hrSecondHeader.seq hrBody)))).mono
          (by dsimp [A, N]; omega)
  · calc
      τ.out = afterHeaders.out ++ choresTagTableWords T tags rows N :=
        houtBody
      _ = κ.out ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits
            (A * Q)) ++
          choresTagTableWords T tags rows N := by
            rw [houtSecond]
      _ = υ.out ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits A) ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits
            (A * Q)) ++
          choresTagTableWords T tags rows N := by
            change θ.out ++
              bitWords (FairDivision.FE.lengthPrefixedNatBits
                (A * Q)) ++
              choresTagTableWords T tags rows N = _
            rw [houtFirst]
      _ = σ.out ++ bitWords
          (expandedCopiedChoresIntegerWord
            (k := k) (Q := Q) (d := d) hT u) := by
            simp [υ, htable, A,
              expandedCopiedChoresIntegerWord,
              FairDivision.FE.rationalInstanceBits,
              bitWords, List.map_append, List.append_assoc]

end ExpandedChoresInstanceWriterRAM
end FairDivision.FE.Hardness
