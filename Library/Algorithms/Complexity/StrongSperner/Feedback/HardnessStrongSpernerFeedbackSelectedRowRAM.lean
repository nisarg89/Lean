import Algorithms.Complexity.StrongSperner.Feedback.HardnessStrongSpernerFeedbackSelectedCellRAM
import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Mathlib.Tactic

/-!
# All sampled sorted wires of one coordinate

This fixed counted loop records the paper-selected rank for every
unary coordinate. The persistent selected-wire bank grows in the same
coordinate-major order as the free-root cycles.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFeedbackSelectedRowRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFeedbackNumeric
open StrongSpernerFeedbackSelectedCellRAM
open StrongSpernerSorterStepLoadRAM
open StrongSpernerParallelNumericGateArrays
open MarketTagArrayPrefix

/-- One capture followed by the unary and flat-index increments. -/
def captureSelectedRowBody : Com :=
  .seq captureSelectedWireCell
    (.seq
      (.assign "feedback.flatIndex"
        (.add (.var "feedback.flatIndex")
          (.lit 1)))
      (.assign "feedback.unary"
        (.add (.var "feedback.unary")
          (.lit 1))))

def captureSelectedWireRow : Com :=
  .seq (.assign "feedback.unary" (.lit 0))
    (.while (.lt (.var "feedback.unary") (.var "feedback.unary.limit")) captureSelectedRowBody)

private def Invariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (coordinate : Fin N)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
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
  ρ.vars "feedback.unary" ≤ M ∧
    ρ.vars "feedback.unary.limit" = M ∧
    ρ.vars "feedback.sampleStride" =
      2 * N * M ∧
    ρ.vars "feedback.flatIndex" =
      M * coordinate.val +
        ρ.vars "feedback.unary" ∧
    WireMapArray finalMap ρ ∧
    PrefixFilled target
      (ρ.arrs "feedback.selectedWire")
      (M * coordinate.val +
        ρ.vars "feedback.unary") ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

theorem captureSelectedWireRow_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (coordinate : Fin N)
    (hB : 2 < B)
    (hMB : M < B)
    (hNMB : N * M < B)
    (hK : paperCopyCount N M < B)
    (hWires :
      C.labelStageWires (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B) :
    let q := paperPurifyGates N M
    let rank := paperFeedbackRank N M hN hM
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
        σ.vars "feedback.unary.limit" = M ∧
        σ.vars "feedback.sampleStride" =
          2 * N * M ∧
        σ.vars "feedback.flatIndex" =
          M * coordinate.val ∧
        WireMapArray finalMap σ ∧
        PrefixFilled target
          (σ.arrs "feedback.selectedWire")
          (M * coordinate.val))
      captureSelectedWireRow
      (fun σ τ =>
        PrefixFilled target
          (τ.arrs "feedback.selectedWire")
          (M * (coordinate.val + 1)) ∧
        τ.vars "feedback.flatIndex" =
          M * (coordinate.val + 1) ∧
        WireMapArray finalMap τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((18 + 4 + 4 + 4) * M + 6) := by
  dsimp
  intro σ ⟨hlimitσ, hstrideσ,
    hflatσ, hmapσ, hprefixσ⟩
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
  let target := selectedWireWords C hM rank
  let I := Invariant C hN hM coordinate
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "feedback.unary" < M)
      captureSelectedRowBody
      (fun ρ θ => I θ ∧
        θ.vars "feedback.unary" =
          ρ.vars "feedback.unary" + 1)
      (18 + 4 + 4) := by
    intro ρ ⟨⟨hle, hlimitρ,
      hstrideρ, hflatρ,
      hmapρ, hprefixρ,
      hinρ, houtρ⟩, hlt⟩
    let j := ρ.vars "feedback.unary"
    let unary : Fin M := ⟨j, hlt⟩
    have hflat :
        (finProdFinEquiv
          (coordinate, unary)).val =
        M * coordinate.val + j := by
      simpa only [Nat.add_comm, unary] using
        finProdFinEquiv_numeric
          coordinate unary
    obtain ⟨υ, rCell, hprefixυ,
      hmapυ, hinυ, houtυ⟩ :=
      (captureSelectedWireCell_spec
        C hN hM coordinate unary
        hB hNMB hK hWires)
        ρ ⟨rfl, hstrideρ,
          by simpa [hflat] using hflatρ,
          hmapρ,
          by simpa [hflat] using hprefixρ⟩
    have hflatB :
        M * coordinate.val + j + 1 < B := by
      have hi : M * coordinate.val + j <
          N * M := by
        simpa [hflat] using
          (finProdFinEquiv
            (coordinate, unary)).isLt
      omega
    have eFlat :
        (Expr.add (.var "feedback.flatIndex")
          (.lit 1)).evalB B υ =
            some (M * coordinate.val + j + 1) := by
      have hreg : υ.vars "feedback.flatIndex" =
          M * coordinate.val + j := by
        rw [rCell.frame_var
          "feedback.flatIndex" (by decide)]
        exact hflatρ
      simpa only [Bop.apply_add, hreg] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "feedback.flatIndex")
            (by simpa [hreg] using
              (by omega :
                M * coordinate.val + j < B)))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hreg,
            Bop.apply_add] using hflatB))
    let η := υ.setVar "feedback.flatIndex"
      (M * coordinate.val + j + 1)
    have rFlat : Run B
        (.assign "feedback.flatIndex"
          (.add (.var "feedback.flatIndex")
            (.lit 1))) υ η 4 := by
      simpa [η, Expr.size] using
        Run.assign eFlat
    have eUnary :
        (Expr.add (.var "feedback.unary")
          (.lit 1)).evalB B η =
            some (j + 1) := by
      have hreg : η.vars "feedback.unary" = j := by
        rw [rFlat.frame_var
          "feedback.unary" (by decide)]
        rw [rCell.frame_var
          "feedback.unary" (by decide)]
      simpa only [Bop.apply_add, hreg] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := η)
            (x := "feedback.unary")
            (by simpa [hreg] using
              unary.isLt.trans hMB))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hreg,
            Bop.apply_add] using
            (by omega : j + 1 < B)))
    let θ := η.setVar "feedback.unary"
      (j + 1)
    have rUnary : Run B
        (.assign "feedback.unary"
          (.add (.var "feedback.unary")
            (.lit 1))) η θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eUnary
    have rBody : Run B captureSelectedRowBody
        ρ θ (18 + 4 + 4) := by
      simpa [captureSelectedRowBody]
        using rCell.seq
          (rFlat.seq rUnary)
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "feedback.unary.limit" (by decide)]
        exact hlimitρ
      · rw [rBody.frame_var
          "feedback.sampleStride"
            (by decide)]
        exact hstrideρ
      · simp [θ, η]
        omega
      · simpa [θ, η,
          WireMapArray] using hmapυ
      · simpa [θ, η,
          Nat.add_assoc, hflat]
          using hprefixυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, j]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "feedback.unary" ≤ M :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "feedback.unary.limit" = M :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "feedback.unary"
    "feedback.unary.limit"
    I M (18 + 4 + 4) hMB
    hle hcount hstep
  have hpre : I
      (σ.setVar "feedback.unary" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      by simp [Env.setVar],
      by simp [Env.setVar]⟩
    · simpa [Env.setVar] using hlimitσ
    · simpa [Env.setVar] using hstrideσ
    · simpa [Env.setVar] using hflatσ
    · simpa [Env.setVar,
        WireMapArray] using hmapσ
    · simpa [Env.setVar] using hprefixσ
  obtain ⟨τ, hr, hIτ, hunaryτ⟩ :=
    hloop σ hpre
  rcases hIτ with
    ⟨_, _, _, hflatτ,
      hmapτ, hprefixτ,
      hinτ, houtτ⟩
  have hFinish :
      M * coordinate.val + M =
        M * (coordinate.val + 1) := by
    ring
  exact ⟨τ,
    by simpa [captureSelectedWireRow]
      using hr,
    by simpa [hunaryτ, hFinish]
      using hprefixτ,
    by simpa [hunaryτ, hFinish]
      using hflatτ,
    hmapτ, hinτ, houtτ⟩

end StrongSpernerFeedbackSelectedRowRAM
end FairDivision.FE.Hardness
