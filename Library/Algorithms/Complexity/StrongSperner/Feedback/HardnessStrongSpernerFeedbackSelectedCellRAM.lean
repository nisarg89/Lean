import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackNumeric
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCoordinateStageRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical capture of one sampled sorted wire

After completing one coordinate's sorter, the wire-map array contains
its final symbolic state. The fixed command computes the manuscript's
sample rank `(j+1)·2NM-1`, reads that wire, and saves it in a persistent
`N*M`-cell feedback array.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackSelectedCellRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFeedbackNumeric
open StrongSpernerSorterScheduleWords
open StrongSpernerSorterNetworkState
open StrongSpernerSorterStepLoadRAM
open MarketTagArrayPrefix

/-- Four assignments and one store, independent of N, M, and q. -/
def captureSelectedWireCell : Com :=
  .seq
    (.assign "feedback.rankOne"
      (.add (.var "feedback.unary") (.lit 1)))
    (.seq
      (.assign "feedback.rankProduct"
        (.mul (.var "feedback.rankOne")
          (.var "feedback.sampleStride")))
      (.seq
        (.assign "feedback.rank"
          (.sub (.var "feedback.rankProduct")
            (.lit 1)))
        (.seq
          (.assign "feedback.selected"
            (.get "sorter.wireMap"
              (.var "feedback.rank")))
          (.store "feedback.selectedWire"
            (.var "feedback.flatIndex")
            (.var "feedback.selected")))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

/-- One paper rank is captured exactly and the persistent selected-wire
prefix advances by one cell. -/
theorem captureSelectedWireCell_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (coordinate : Fin N) (unary : Fin M)
    (hB : 2 < B)
    (hNM : N * M < B)
    (hK : paperCopyCount N M < B)
    (hWires :
      C.labelStageWires (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B) :
    let q := paperPurifyGates N M
    let rank := paperFeedbackRank N M hN hM
    let i : Fin N × Fin M :=
      (coordinate, unary)
    let finalMap :=
      (comparatorNetworkConstruction
        (paperBitonicSteps (q + 1)) 0
        (parallelSorterBefore
          (C.labelStageOutputWireAt hM)
          coordinate)
        (parallelSorterOutputWire
          (C.labelStageWires_pos q)
          coordinate)).2
    let target := selectedWireWords C hM rank
    Spec B
      (fun σ =>
        σ.vars "feedback.unary" = unary.val ∧
        σ.vars "feedback.sampleStride" =
          2 * N * M ∧
        σ.vars "feedback.flatIndex" =
          (finProdFinEquiv i).val ∧
        WireMapArray finalMap σ ∧
        PrefixFilled target
          (σ.arrs "feedback.selectedWire")
          (finProdFinEquiv i).val)
      captureSelectedWireCell
      (fun σ τ =>
        PrefixFilled target
          (τ.arrs "feedback.selectedWire")
          ((finProdFinEquiv i).val + 1) ∧
        WireMapArray finalMap τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  dsimp
  intro σ ⟨hUnaryσ, hStrideσ,
    hFlatσ, hMapσ, hPrefixσ⟩
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
  let i : Fin N × Fin M :=
    (coordinate, unary)
  let flat := (finProdFinEquiv i).val
  let r := feedbackSampleIndex N M unary.val
  let selected :=
    (C.sortedLabelWire hM
      coordinate (rank i)).val
  let target := selectedWireWords C hM rank
  have hCopyCount : q + 1 =
      paperCopyCount N M :=
    paperPurifyGates_add_one N M hN hM
  have hRank : (rank i).val = r := by
    exact paperFeedbackRank_numeric
      N M hN hM i
  have hRankCopy : r < q + 1 := hRank ▸ (rank i).isLt
  have hRankB : r < B := by
    exact hRankCopy.trans (hCopyCount.symm ▸ hK)
  have hStridePos : 0 < 2 * N * M := by
    have hMp : 0 < M := by omega
    positivity
  have hProduct :
      (unary.val + 1) *
        (2 * N * M) = r + 1 := by
    change (unary.val + 1) * (2 * N * M) = ((unary.val + 1) * (2 * N * M) - 1) + 1
    exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) hStridePos))).symm
  have hProductB : (unary.val + 1) * (2 * N * M) < B := by
    rw [hProduct]
    exact (Nat.succ_le_of_lt hRankCopy).trans_lt (hCopyCount.symm ▸ hK)
  have hOneB : unary.val + 1 < B := by
    have hmul : unary.val + 1 ≤
        (unary.val + 1) * (2 * N * M) := by
      nlinarith
    omega
  have hStrideB : 2 * N * M < B := by
    have hProductBound :
        (unary.val + 1) * (2 * N * M) =
          r + 1 := hProduct
    have hMul : 2 * N * M ≤
        (unary.val + 1) * (2 * N * M) := by
      nlinarith
    omega
  have hSelectedB : selected < B :=
    (C.sortedLabelWire hM
      coordinate (rank i)).isLt.trans
        (by
          change C.labelStageWires q + N * paperSorterSteps (q + 1) * 5 < B
          rw [hCopyCount]
          exact hWires)
  have hMB : M < B := (Nat.le_mul_of_pos_left M hN).trans_lt hNM
  have eOne :
      (Expr.add (.var "feedback.unary")
        (.lit 1)).evalB B σ =
          some (unary.val + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalVar σ "feedback.unary"
          unary.val
          (unary.isLt.trans hMB)
          hUnaryσ)
        (evalB_lit (by omega : 1 < B))
        hOneB)
  let σ0 := σ.setVar "feedback.rankOne"
    (unary.val + 1)
  have r0 : Run B
      (.assign "feedback.rankOne"
        (.add (.var "feedback.unary")
          (.lit 1))) σ σ0 4 := by
    simpa [σ0, Expr.size] using
      Run.assign eOne
  have eProduct :
      (Expr.mul (.var "feedback.rankOne")
        (.var "feedback.sampleStride")).evalB B σ0 =
          some ((unary.val + 1) *
            (2 * N * M)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar σ0 "feedback.rankOne"
          (unary.val + 1) hOneB rfl)
        (evalVar σ0
          "feedback.sampleStride"
          (2 * N * M) hStrideB
          (by simpa [σ0] using hStrideσ))
        hProductB)
  let σ1 := σ0.setVar
    "feedback.rankProduct"
    ((unary.val + 1) * (2 * N * M))
  have r1 : Run B
      (.assign "feedback.rankProduct"
        (.mul (.var "feedback.rankOne")
          (.var "feedback.sampleStride")))
      σ0 σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eProduct
  have eRank :
      (Expr.sub (.var "feedback.rankProduct")
        (.lit 1)).evalB B σ1 =
          some r := by
    have hEq :
        (unary.val + 1) * (2 * N * M) - 1 =
          r := by
      simp [r, feedbackSampleIndex]
    rw [← hEq]
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub)
        (evalVar σ1
          "feedback.rankProduct"
          ((unary.val + 1) * (2 * N * M))
          hProductB rfl)
        (evalB_lit (by omega : 1 < B))
        hRankB)
  let σ2 := σ1.setVar "feedback.rank" r
  have r2 : Run B
      (.assign "feedback.rank"
        (.sub (.var "feedback.rankProduct")
          (.lit 1))) σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign eRank
  have hFinalCell :
      (σ2.arrs "sorter.wireMap")[r]? =
        some selected := by
    have hmap : σ2.arrs "sorter.wireMap" =
        wireWords
          (comparatorNetworkConstruction
            (paperBitonicSteps (q + 1)) 0
            (parallelSorterBefore
              (C.labelStageOutputWireAt hM)
              coordinate)
            (parallelSorterOutputWire
              (C.labelStageWires_pos q)
              coordinate)).2 := by
      simpa [WireMapArray, σ2,
        σ1, σ0] using hMapσ
    rw [hmap, ← hRank]
    have hcell := wireWords_at
      (comparatorNetworkConstruction
        (paperBitonicSteps (q + 1)) 0
        (parallelSorterBefore
          (C.labelStageOutputWireAt hM)
          coordinate)
        (parallelSorterOutputWire
          (C.labelStageWires_pos q)
          coordinate)).2 (rank i)
    rw [List.getElem?_eq_getElem (by rw [wireWords_length]; exact (rank i).isLt)]
    rw [hcell] <;> rfl
  have eSelected :
      (Expr.get "sorter.wireMap"
        (.var "feedback.rank")).evalB B σ2 = some selected := by
    exact evalB_get
      (evalVar σ2 "feedback.rank"
        r hRankB rfl)
      hFinalCell hSelectedB
  let σ3 := σ2.setVar
    "feedback.selected" selected
  have r3 : Run B
      (.assign "feedback.selected"
        (.get "sorter.wireMap"
          (.var "feedback.rank")))
      σ2 σ3 3 := by
    simpa [σ3, Expr.size] using
      Run.assign eSelected
  have eFlat :
      (Expr.var "feedback.flatIndex").evalB B σ3 = some flat := by
    exact evalVar σ3 "feedback.flatIndex"
      flat ((finProdFinEquiv i).isLt.trans
        hNM)
      (by simpa [σ3, σ2, σ1, σ0,
        flat] using hFlatσ)
  have eValue :
      (Expr.var "feedback.selected").evalB B σ3 = some selected :=
    evalVar σ3 "feedback.selected"
      selected hSelectedB rfl
  have hTargetBound : flat < target.length := by
    rw [show target.length = N * M from selectedWireWords_length C hM rank]
    exact (finProdFinEquiv i).isLt
  have hcapacity : flat < (σ3.arrs "feedback.selectedWire").length := by
    rw [show σ3.arrs "feedback.selectedWire" =
      σ.arrs "feedback.selectedWire" by
        simp [σ3, σ2, σ1, σ0],
      hPrefixσ.1,
      selectedWireWords_length]
    exact (finProdFinEquiv i).isLt
  let τ := σ3.setArr
    "feedback.selectedWire" flat selected
  have rStore : Run B
      (.store "feedback.selectedWire"
        (.var "feedback.flatIndex")
        (.var "feedback.selected"))
      σ3 τ 3 := by
    simpa [τ, Expr.size] using
      Run.store eFlat eValue hcapacity
  have hTarget : target[flat]'hTargetBound = selected := by
    exact selectedWireWords_at
      C hM rank i
  have hPrefixτ : PrefixFilled target
      (τ.arrs "feedback.selectedWire")
      (flat + 1) := by
    simpa [τ, σ3, σ2, σ1,
      σ0, Env.setArr,
      hTarget] using
      (PrefixFilled.step target
        (σ.arrs "feedback.selectedWire")
        flat hPrefixσ hTargetBound)
  have hMapτ : WireMapArray
      (comparatorNetworkConstruction
        (paperBitonicSteps (q + 1)) 0
        (parallelSorterBefore
          (C.labelStageOutputWireAt hM)
          coordinate)
        (parallelSorterOutputWire
          (C.labelStageWires_pos q)
          coordinate)).2 τ := by
    simpa [WireMapArray, τ,
      σ3, σ2, σ1, σ0]
      using hMapσ
  have rAll := r0.seq (r1.seq
    (r2.seq (r3.seq rStore)))
  exact ⟨τ,
    by simpa [captureSelectedWireCell]
      using rAll,
    hPrefixτ, hMapτ,
    rAll.frame_inp (by decide),
    rAll.out_eq (by decide)⟩

end StrongSpernerFeedbackSelectedCellRAM
end FairDivision.FE.Hardness
