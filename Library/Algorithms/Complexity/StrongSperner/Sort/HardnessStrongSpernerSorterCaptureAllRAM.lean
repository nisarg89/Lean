import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerSorterCaptureStageRAM
import Mathlib.Tactic

/-!
# Full paper sorter descriptors and all selected feedback wires

The outer coordinate loop now performs both physical tasks in one
pass: emit the complete five-gate comparator bank and save the M
sampled sorted-wire references before resetting the current map.
The result is the exact preliminary circuit descriptor bank plus the
exact finite selected-wire table.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerSorterCaptureAllRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerSorterCaptureStageRAM
open StrongSpernerFeedbackNumeric
open StrongSpernerSorterInputWireNumeric
open StrongSpernerSorterNumericAddresses
open StrongSpernerSorterStepLoadRAM
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM
open MarketTagArrayPrefix

/-- Fixed physical source program for the entire preliminary sorter
and its selected-wire table. -/
def sorterCaptureOuterBody : Com :=
  .seq emitSorterCaptureStage
    (.assign "sorter.coordinate"
      (.add (.var "sorter.coordinate")
        (.lit 1)))

def emitAllSorterCaptured : Com :=
  .seq (.assign "feedback.flatIndex" (.lit 0))
    (.seq (.assign "sorter.coordinate" (.lit 0))
      (.while (.lt (.var "sorter.coordinate") (.var "sorter.coordinate.limit")) sorterCaptureOuterBody))

private def Invariant
    {N M gates : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  let cursor := sorterGateBase
    (C.labelStageGates q) N (q + 1)
    (ρ.vars "sorter.coordinate") 0
  ρ.vars "sorter.coordinate" ≤ N ∧
    ρ.vars "sorter.coordinate.limit" = N ∧
    ρ.vars "sorter.rawGateBase" =
      N * unaryDecoderGates M + gates ∧
    ρ.vars "sorter.oldWires" =
      C.labelStageWires q ∧
    ρ.vars "sorter.fiveSteps" =
      5 * paperSorterSteps (q + 1) ∧
    ρ.vars "sorter.correctedGates" =
      N * unaryDecoderGates M + gates + N * 4 ∧
    ρ.vars "sorter.labelBase" =
      labelBoolWireBase N M q ∧
    ρ.vars "sorter.copy.limit" = q + 1 ∧
    ρ.vars "sorter.step.limit" =
      paperSorterSteps (q + 1) ∧
    ρ.vars "sorter.slot.limit" = 5 ∧
    ρ.vars "sorter.zero" = 0 ∧
    (ρ.arrs "sorter.wireMap").length =
      q + 1 ∧
    ScheduleArrays (q + 1) ρ ∧
    ρ.vars "source.gate.i" = cursor ∧
    DescriptorPrefixes D cursor ρ ∧
    ρ.vars "feedback.unary.limit" = M ∧
    ρ.vars "feedback.sampleStride" =
      2 * N * M ∧
    ρ.vars "feedback.flatIndex" =
      M * ρ.vars "sorter.coordinate" ∧
    PrefixFilled
      (selectedWireWords C hM rank)
      (ρ.arrs "feedback.selectedWire")
      (M * ρ.vars "sorter.coordinate") ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- The exact preliminary circuit and selected-wire table are both
physically produced in coordinate-major order. -/
theorem emitAllSorterCaptured_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (hN : 0 < N) (hM : 2 ≤ M)
    (hB : 9 < B)
    (hNB : N < B)
    (hMB : M < B)
    (hNM : N * M < B)
    (hK : paperCopyCount N M < B)
    (hsteps : paperSorterSteps
      (paperCopyCount N M) < B)
    (hOldWires :
      C.labelStageWires
        (paperPurifyGates N M) < B)
    (hFinalWires :
      C.labelStageWires
        (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hFinalGates :
      C.labelStageGates
        (paperPurifyGates N M) +
        (N * paperSorterSteps
          (paperCopyCount N M)) * 5 < B)
    (hRawBase :
      N * unaryDecoderGates M + gates < B)
    (hFiveSteps :
      5 * paperSorterSteps
        (paperCopyCount N M) < B)
    (hCoordinateBounds :
      ∀ coordinate : Fin N,
        4 * coordinate.val < B ∧
        correctedOutputAddress N M gates
          coordinate.val < B ∧
        (5 * paperSorterSteps
          (paperCopyCount N M)) *
            coordinate.val < B ∧
        C.labelStageWires
          (paperPurifyGates N M) +
          (5 * paperSorterSteps
            (paperCopyCount N M)) *
              coordinate.val < B) :
    let q := paperPurifyGates N M
    let rank := paperFeedbackRank N M hN hM
    let D := freePurifyStrongSpernerSorterCircuit
      C hM q
    Spec B
      (fun σ =>
        σ.vars "sorter.coordinate.limit" = N ∧
        σ.vars "sorter.rawGateBase" =
          N * unaryDecoderGates M + gates ∧
        σ.vars "sorter.oldWires" =
          C.labelStageWires q ∧
        σ.vars "sorter.fiveSteps" =
          5 * paperSorterSteps (q + 1) ∧
        σ.vars "sorter.correctedGates" =
          N * unaryDecoderGates M + gates + N * 4 ∧
        σ.vars "sorter.labelBase" =
          labelBoolWireBase N M q ∧
        σ.vars "sorter.copy.limit" = q + 1 ∧
        σ.vars "sorter.step.limit" =
          paperSorterSteps (q + 1) ∧
        σ.vars "sorter.slot.limit" = 5 ∧
        σ.vars "sorter.zero" = 0 ∧
        (σ.arrs "sorter.wireMap").length =
          q + 1 ∧
        ScheduleArrays (q + 1) σ ∧
        σ.vars "source.gate.i" =
          C.labelStageGates q ∧
        DescriptorPrefixes D
          (C.labelStageGates q) σ ∧
        σ.vars "feedback.unary.limit" = M ∧
        σ.vars "feedback.sampleStride" =
          2 * N * M ∧
        (σ.arrs "feedback.selectedWire").length =
          N * M)
      emitAllSorterCaptured
      (fun σ τ =>
        GateDescriptorArrays D τ ∧
        τ.arrs "feedback.selectedWire" =
          selectedWireWords C hM rank ∧
        τ.vars "source.gate.i" =
          C.labelStageGates q +
            (N * paperSorterSteps (q + 1)) * 5 ∧
        τ.vars "sorter.coordinate" = N ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (2 + ((14 + ((21 + 4 + 4) * (q + 1) + 6) +
        ((6 + 6 + 22 +
          ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
          paperSorterSteps (q + 1) + 6) +
        ((18 + 4 + 4 + 4) * M + 6) + 4 + 4) *
        N + 6)) := by
  dsimp
  intro σ ⟨hlimitσ, hrawσ,
    holdσ, hfiveσ,
    hcorrectedσ, hlabelσ,
    hcopyσ, hstepσ, hslotσ,
    hzeroσ, hmaplenσ,
    hschedσ, hcursorσ,
    hprefixσ, hunaryLimitσ,
    hstrideσ, hselectedLenσ⟩
  let q := paperPurifyGates N M
  let rank := paperFeedbackRank N M hN hM
  let D := freePurifyStrongSpernerSorterCircuit
    C hM q
  let target := selectedWireWords C hM rank
  let I := Invariant C hN hM σ.inp σ.out
  let stageCost :=
    14 + ((21 + 4 + 4) * (q + 1) + 6) +
      ((6 + 6 + 22 +
        ((46 + 4 + 4 + 4) * 5 + 6) + 6 + 4 + 4) *
        paperSorterSteps (q + 1) + 6) +
      ((18 + 4 + 4 + 4) * M + 6)
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "sorter.coordinate" < N)
      sorterCaptureOuterBody
      (fun ρ θ => I θ ∧
        θ.vars "sorter.coordinate" =
          ρ.vars "sorter.coordinate" + 1)
      (stageCost + 4) := by
    intro ρ ⟨⟨hle, hlimitρ,
      hrawρ, holdρ, hfiveρ,
      hcorrectedρ, hlabelρ,
      hcopyρ, hstepρ, hslotρ,
      hzeroρ, hmaplenρ,
      hschedρ, hcursorρ,
      hprefixρ, hunaryρ,
      hstrideρ, hflatρ,
      hselectedρ, hinρ,
      houtρ⟩, hlt⟩
    let k := ρ.vars "sorter.coordinate"
    let coordinate : Fin N := ⟨k, hlt⟩
    obtain ⟨hfour, houtput,
      hproduct, hbase⟩ :=
      hCoordinateBounds coordinate
    obtain ⟨υ, rStage, hschedυ,
      hprefixυ, hcursorυ,
      hcoordυ, hmaplenυ,
      hselectedυ, hflatυ,
      hinυ, houtυ⟩ :=
      (emitSorterCaptureStage_spec
        C hN hM coordinate
        hB hNB hMB hNM hK
        hsteps hOldWires
        hFinalWires hFinalGates
        hRawBase hfour houtput
        hFiveSteps hproduct hbase)
        ρ ⟨rfl, hrawρ,
          holdρ, hfiveρ,
          hcorrectedρ, hlabelρ,
          hcopyρ, hstepρ,
          hslotρ, hzeroρ,
          hmaplenρ, hschedρ,
          hcursorρ, hprefixρ,
          hunaryρ, hstrideρ,
          hflatρ, hselectedρ⟩
    have eNext :
        (Expr.add (.var "sorter.coordinate")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add, hcoordυ, coordinate] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "sorter.coordinate")
            (by simpa [hcoordυ] using
              coordinate.isLt.trans hNB))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hcoordυ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "sorter.coordinate"
      (k + 1)
    have rIncrement : Run B
        (.assign "sorter.coordinate"
          (.add (.var "sorter.coordinate")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B sorterCaptureOuterBody
        ρ θ (stageCost + 4) := by
      simpa [sorterCaptureOuterBody,
        stageCost] using
        rStage.seq rIncrement
    have hCursorNext :
        sorterGateBase
          (C.labelStageGates q) N (q + 1)
          k (paperSorterSteps (q + 1)) =
        sorterGateBase
          (C.labelStageGates q) N (q + 1)
          (k + 1) 0 := by
      simp [sorterGateBase]
      ring
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "sorter.coordinate.limit"
            (by decide)]
        exact hlimitρ
      · rw [rBody.frame_var
          "sorter.rawGateBase" (by decide)]
        exact hrawρ
      · rw [rBody.frame_var
          "sorter.oldWires" (by decide)]
        exact holdρ
      · rw [rBody.frame_var
          "sorter.fiveSteps" (by decide)]
        exact hfiveρ
      · rw [rBody.frame_var
          "sorter.correctedGates"
            (by decide)]
        exact hcorrectedρ
      · rw [rBody.frame_var
          "sorter.labelBase" (by decide)]
        exact hlabelρ
      · rw [rBody.frame_var
          "sorter.copy.limit" (by decide)]
        exact hcopyρ
      · rw [rBody.frame_var
          "sorter.step.limit" (by decide)]
        exact hstepρ
      · rw [rBody.frame_var
          "sorter.slot.limit" (by decide)]
        exact hslotρ
      · rw [rBody.frame_var
          "sorter.zero" (by decide)]
        exact hzeroρ
      · simpa [θ] using hmaplenυ
      · simpa [θ, ScheduleArrays, Env.setVar] using hschedυ
      · change υ.vars "source.gate.i" = sorterGateBase (C.labelStageGates q) N (q + 1) (k + 1) 0
        rw [← hCursorNext]
        exact hcursorυ
      · change DescriptorPrefixes D (sorterGateBase (C.labelStageGates q) N (q + 1) (k + 1) 0) υ
        rw [← hCursorNext]
        exact hprefixυ
      · rw [rBody.frame_var
          "feedback.unary.limit"
            (by decide)]
        exact hunaryρ
      · rw [rBody.frame_var
          "feedback.sampleStride"
            (by decide)]
        exact hstrideρ
      · simpa [θ] using hflatυ
      · simpa [θ] using hselectedυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "sorter.coordinate" ≤ N :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "sorter.coordinate.limit" = N :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "sorter.coordinate"
    "sorter.coordinate.limit"
    I N (stageCost + 4) hNB
    hle hcount hstep
  let σ₀ := σ.setVar "feedback.flatIndex" 0
  have rClear : Run B (.assign "feedback.flatIndex" (.lit 0)) σ σ₀ 2 :=
    Run.assign (evalB_lit (by omega : 0 < B))
  have hpre : I
      (σ₀.setVar "sorter.coordinate" 0) := by
    refine ⟨by simp [σ₀, Env.setVar],
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_,
      by simp [σ₀, Env.setVar],
      by simp [σ₀, Env.setVar]⟩
    · simpa [σ₀, Env.setVar] using hlimitσ
    · simpa [σ₀, Env.setVar] using hrawσ
    · simpa [σ₀, Env.setVar] using holdσ
    · simpa [σ₀, Env.setVar] using hfiveσ
    · simpa [σ₀, Env.setVar] using hcorrectedσ
    · simpa [σ₀, Env.setVar] using hlabelσ
    · simpa [σ₀, Env.setVar] using hcopyσ
    · simpa [σ₀, Env.setVar] using hstepσ
    · simpa [σ₀, Env.setVar] using hslotσ
    · simpa [σ₀, Env.setVar] using hzeroσ
    · simpa [σ₀, Env.setVar] using hmaplenσ
    · simpa [σ₀, Env.setVar,
        ScheduleArrays] using hschedσ
    · simpa [σ₀, Env.setVar,
        sorterGateBase] using hcursorσ
    · simpa [σ₀, Env.setVar,
        sorterGateBase,
        DescriptorPrefixes] using hprefixσ
    · simpa [σ₀, Env.setVar] using hunaryLimitσ
    · simpa [σ₀, Env.setVar] using hstrideσ
    · simp [σ₀, Env.setVar]
    · exact PrefixFilled.zero target _
        (by simpa [target,
          selectedWireWords_length,
          σ₀, Env.setVar] using hselectedLenσ)
  obtain ⟨τ, hr, hIτ,
    hcoordτ⟩ := hloop σ₀ hpre
  rcases hIτ with
    ⟨_, _, _, _, _, _, _,
      _, _, _, _, _, _,
      hcursorτ, hprefixτ,
      _, _, _, hselectedτ,
      hinτ, houtτ⟩
  have hFinish : sorterGateBase
      (C.labelStageGates q) N (q + 1)
      N 0 =
      C.labelStageGates q +
        (N * paperSorterSteps (q + 1)) * 5 := by
    simp [sorterGateBase]
    ring
  have hLast := (congrArg (fun k => sorterGateBase (C.labelStageGates q) N (q + 1) k 0) hcoordτ).trans hFinish
  have hArrays : GateDescriptorArrays D τ := by
    apply descriptorPrefixes_finish D τ
    exact Eq.mp (congrArg (fun cursor : ℕ => DescriptorPrefixes D cursor τ) hLast) hprefixτ
  have hSelectedExact :
      τ.arrs "feedback.selectedWire" =
        target := by
    exact PrefixFilled.finish target _
      (by
        rw [show target.length = N * M from selectedWireWords_length C hM rank, Nat.mul_comm N M, ← hcoordτ]
        exact hselectedτ)
  exact ⟨τ,
    by simpa only [emitAllSorterCaptured, stageCost] using rClear.seq hr,
    hArrays, hSelectedExact,
    hcursorτ.trans hLast,
    hcoordτ, hinτ, houtτ⟩

end StrongSpernerSorterCaptureAllRAM
end FairDivision.FE.Hardness
