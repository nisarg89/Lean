import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedFlatCursorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedRowIndexRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalRowIndexList
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryPrefixArray
import Mathlib.Tactic

/-!
# One physical common-grid row-index store

A flat copied-market cursor is decoded to its expanded-agent row.
The fixed row classifier computes that row's common-grid numerator,
which is stored in the second array consumed by both public writers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedRowCellStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- One fixed physical row-index array cell. -/
def storeNextRowIndex : Com :=
  .seq ExpandedFlatCursorRAM.decodeCursor
    (.seq ExpandedRowIndexRAM.computeRowIndex
      (.seq (.store "copy.rows"
        (.var "copy.i") (.var "copy.r"))
        (.assign "copy.i"
          (.add (.var "copy.i") (.lit 1)))))

/-- One cell extends the exact row-index array prefix. -/
theorem storeNextRowIndex_spec
    {n k T Q : ℕ} (hT : 0 < T)
    (B j : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hMB : expandedAgentCount n k T * Q < B)
    (hNB : expandedAgentCount n k T *
      (expandedAgentCount n k T * Q) < B)
    (hQB : Q < B)
    (hnB : n < B) (hkB : k < B) (hTB : T < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hfourTB : 4 * T + 3 < B)
    (hj : j < expandedAgentCount n k T *
      (expandedAgentCount n k T * Q)) :
    let A := expandedAgentCount n k T
    let M := A * Q
    let target := expandedPhysicalRowIndexList
      (n := n) (k := k) (T := T) (Q := Q) hT
    Spec B
      (fun σ =>
        σ.arrs "copy.rows" =
          categoryPrefixArray target j ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.Q" = Q ∧
        σ.vars "copy.i" = j ∧
        σ.vars "table.cols" = M ∧
        σ.vars "copy.good" = 0 ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.interpLen" = 2 * T - 1)
      storeNextRowIndex
      (fun σ τ =>
        τ.arrs "copy.rows" =
          categoryPrefixArray target (j + 1) ∧
        τ.vars "copy.i" = j + 1 ∧
        τ.out = σ.out)
      57 := by
  dsimp
  intro σ ⟨hprefix, hnreg, hkreg, hTreg,
    hQreg, hireg, hcols, hgood,
    horiginals, htwice, hinterpLen⟩
  let A := expandedAgentCount n k T
  let M := A * Q
  let N := A * M
  let target := expandedPhysicalRowIndexList
    (n := n) (k := k) (T := T) (Q := Q) hT
  have hjB : j < B := hj.trans hNB
  have hrowB : j / M < B :=
    (Nat.div_le_self j M).trans_lt hjB
  obtain ⟨υ, hrDecode, hrowDecoded,
    _, harrDecode, houtDecode⟩ :=
    (ExpandedFlatCursorRAM.decodeCursor_spec
      B j M hjB hMB)
      σ ⟨hireg, hcols⟩
  have hυn : υ.vars "copy.n" = n := by
    rw [hrDecode.frame_var "copy.n" (by decide)]
    exact hnreg
  have hυk : υ.vars "copy.k" = k := by
    rw [hrDecode.frame_var "copy.k" (by decide)]
    exact hkreg
  have hυT : υ.vars "copy.T" = T := by
    rw [hrDecode.frame_var "copy.T" (by decide)]
    exact hTreg
  have hυGood : υ.vars "copy.good" = 0 := by
    rw [hrDecode.frame_var "copy.good" (by decide)]
    exact hgood
  have hυOriginals : υ.vars "copy.originals" = n * k := by
    rw [hrDecode.frame_var "copy.originals" (by decide)]
    exact horiginals
  have hυTwice : υ.vars "copy.twice" = 2 * (n * k) := by
    rw [hrDecode.frame_var "copy.twice" (by decide)]
    exact htwice
  have hυLen : υ.vars "copy.interpLen" = 2 * T - 1 := by
    rw [hrDecode.frame_var "copy.interpLen" (by decide)]
    exact hinterpLen
  obtain ⟨θ, hrRow, hrowValue,
    harrRow, houtRow⟩ :=
    (ExpandedRowIndexRAM.computeRowIndex_spec
      B n k T (j / M) 0 hT
      hrowB (by omega : 0 < B)
      hnB hkB hTB horiginalsB htwiceB
      hinterpLenB hfourTB)
      υ ⟨hυn, hυk, hυT, hrowDecoded,
        hυGood, hυOriginals, hυTwice, hυLen⟩
  have hθi : θ.vars "copy.i" = j := by
    rw [hrRow.frame_var "copy.i" (by decide),
      hrDecode.frame_var "copy.i" (by decide)]
    exact hireg
  have hθRows : θ.arrs "copy.rows" =
      categoryPrefixArray target j := by
    rw [harrRow, harrDecode]
    exact hprefix
  have htargetLen : target.length = N := by
    exact expandedPhysicalRowIndexList_length hT
  have hjTarget : j < target.length := by
    simpa [htargetLen, N, M, A] using hj
  have htargetValue : target[j] =
      expandedNumericRowIndex n k T hT (j / M) := by
    have hget := expandedPhysicalRowIndexList_get hT j hj
    simpa [target, M, A] using hget
  have hrTarget : θ.vars "copy.r" = target[j] := by
    rw [hrowValue]
    exact htargetValue.symm
  have htargetBound : target[j] ≤ 2 * T :=
    expandedPhysicalRowIndexList_bounded hT
      target[j] (List.getElem_mem hjTarget)
  have hrB : target[j] < B := by omega
  have hidxEval : (Expr.var "copy.i").evalB B θ =
      some j := by
    simpa only [hθi] using
      (evalB_var (B := B) (σ := θ) (x := "copy.i")
        (by simpa only [hθi] using hjB))
  have hrEval : (Expr.var "copy.r").evalB B θ =
      some target[j] := by
    simpa only [hrTarget] using
      (evalB_var (B := B) (σ := θ) (x := "copy.r")
        (by simpa only [hrTarget] using hrB))
  let κ := θ.setArr "copy.rows" j target[j]
  have hrStore : Run B
      (.store "copy.rows"
        (.var "copy.i") (.var "copy.r"))
      θ κ 3 := by
    have harrayIdx : j <
        (θ.arrs "copy.rows").length := by
      rw [hθRows, categoryPrefixArray_length]
      exact hjTarget
    simpa [κ, Expr.size] using
      Run.store hidxEval hrEval harrayIdx
  have hκRows : κ.arrs "copy.rows" =
      categoryPrefixArray target (j + 1) := by
    simp [κ, hθRows,
      categoryPrefixArray_step target j hjTarget]
  have hκi : κ.vars "copy.i" = j := by
    simpa [κ] using hθi
  have hnextB : j + 1 < B := by omega
  have hnextEval :
      (Expr.add (.var "copy.i") (.lit 1)).evalB B κ =
        some (j + 1) := by
    have hiEval : (Expr.var "copy.i").evalB B κ =
        some j := by
      simpa only [hκi] using
        (evalB_var (B := B) (σ := κ) (x := "copy.i")
          (by simpa only [hκi] using hjB))
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval
        (evalB_lit (by omega : 1 < B)) hnextB)
  let τ := κ.setVar "copy.i" (j + 1)
  have hrInc : Run B
      (.assign "copy.i"
        (.add (.var "copy.i") (.lit 1)))
      κ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnextEval
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [storeNextRowIndex] using
      hrDecode.seq (hrRow.seq (hrStore.seq hrInc))
  · simpa [τ] using hκRows
  · simp [τ]
  · simp [τ, κ, houtRow, houtDecode]

end ExpandedRowCellStoreRAM
end FairDivision.FE.Hardness
