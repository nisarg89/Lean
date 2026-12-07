import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskBuildWriteRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTParserCountsRAM
import Lax109476Proofs.RamReadBody
import Mathlib.Tactic

/-!
# Dimension-independent exact FE padded-KKT LP tape preparation

The selector commands and the final writer are fixed syntax. The padded
row/column registers are regenerated after the data builder, because that
builder may use them as scratch. This is the command needed for one
function-level RAM polytime witness, valid for every decoded query.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTMaskBuildWriteDynamicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

private def N (q : SpernerQPPaddedKKTQuery) : ℕ :=
  spernerQPRowCount q.n q.m
private def L {r s : ℕ} (P : Program ℚ r s) : ℕ :=
  (flatProgramData P).length

def prepareAndWriteDynamic (maskSelector datumSelector : Com) : Com :=
  .seq (SpernerQPTightMaskBuildRAM.buildMask maskSelector)
    (.seq (Lax109476Proofs.RamBuildVector.build "fe.lp" datumSelector)
      (.seq SpernerQPPaddedKKTParserCountsRAM.initializeCounts
        (writeProgramFromFlatArrayDynamic "fe.lp")))

theorem prepareAndWriteDynamic_spec {r s : ℕ}
    (q : SpernerQPPaddedKKTQuery) (P : Program ℚ r s)
    (B H M maskCost datumCost : ℕ)
    (maskSelector datumSelector : Com)
    (hB : 1 < B) (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hCountGuard : 100 * (H + 4) ^ 2 < B)
    (hNB : N q < B) (hLB : L P < B)
    (hMB : M < B)
    (hr : r = spernerQPPaddedKKTRowCount q.n q.m)
    (hs : s = spernerQPPaddedKKTSplitCount q.n q.m)
    (hheight : ∀ a ∈ flatProgramData P, Height a M)
    (hmaskSelector : ∀ i : Fin (N q),
      Spec B
        (fun σ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q σ ∧
          σ.vars "mask.i" = i.val)
        maskSelector
        (fun _ τ => SpernerQPTightMaskBuildRAM.MaskBuildInvariant q τ ∧
          τ.vars "mask.i" = i.val ∧
          τ.vars "mask.bit" =
            (SpernerQPPaddedKKTMaskReadRAM.bitWord
              (spernerQPDetectedTightMaskWord q.v q.rho q.M₀
                q.w q.x q.D q.C)).getD i.val 0)
        maskCost)
    (hdatumSelector : ∀ i : Fin (L P),
      Spec B
        (fun σ =>
          SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
          σ.vars "build.i" = i.val ∧
          σ.vars "build.count" = L P)
        datumSelector
        (fun _ τ =>
          SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
          FractionOutput ((flatProgramData P).get i) τ)
        datumCost)
    (hmaskLP : ∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ maskSelector.warrs)
    (hmaskCount : "build.count" ∉ maskSelector.wvars)
    (hmaskNoWrite : maskSelector.NoWrite)
    (hdatumIndex : "build.i" ∉ datumSelector.wvars)
    (hdatumCount : "build.count" ∉ datumSelector.wvars)
    (hdatumLP : ∀ suffix ∈ Lax109476Proofs.RamCopy.suffixes,
      "fe.lp" ++ suffix ∉ datumSelector.warrs)
    (hdatumNoWrite : datumSelector.NoWrite) :
    Spec B
      (fun σ => q.Represented σ ∧
        (σ.arrs "fe.mask").length = N q ∧
        σ.vars "mask.count" = N q ∧
        Extents "fe.lp" (L P) σ ∧
        σ.vars "build.count" = L P)
      (prepareAndWriteDynamic maskSelector datumSelector)
      (fun σ τ => τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram P)
      ((maskCost + 11) * N q + (datumCost + 91) * L P + 144) := by
  intro σ ⟨hq, hMaskLen, hMaskCount, hLPExt, hBuildCount⟩
  obtain ⟨τ₁, hr₁, hq₁, hmask₁, _⟩ :=
    (SpernerQPTightMaskBuildRAM.buildMask_spec
      B maskCost q maskSelector hB hNB hmaskSelector)
      σ ⟨hq, hMaskLen, hMaskCount⟩
  have hLPExt₁ : Extents "fe.lp" (L P) τ₁ :=
    extents_frame hr₁ "fe.lp" (L P) hLPExt (by
      intro suffix hsuf
      have h := hmaskLP suffix hsuf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
      rcases hsuf with rfl | rfl | rfl
      all_goals simp [SpernerQPTightMaskBuildRAM.buildMask,
        Lib.Fill.put, Com.warrs, h]
      all_goals exact h)
  have hBuildCount₁ : τ₁.vars "build.count" = L P :=
    (hr₁.frame_var "build.count" (by
      simp [SpernerQPTightMaskBuildRAM.buildMask,
        Lib.Fill.put, Com.wvars, hmaskCount])).trans hBuildCount
  obtain ⟨τ₂, hr₂, hmasked₂, hrep₂, hBuildCount₂⟩ :=
    (SpernerQPPaddedKKTMaskFlatDataBuilder.buildMaskedFlatProgramData_spec
      q P B M datumCost datumSelector hB hLB hMB hheight
      hdatumSelector hdatumIndex hdatumCount hdatumLP)
      τ₁ ⟨⟨hq₁, hmask₁⟩, hLPExt₁, hBuildCount₁⟩
  obtain ⟨τ₃, hr₃, hrows₃, hsplit₃, _⟩ :=
    (SpernerQPPaddedKKTParserCountsRAM.initializeCounts_spec
      B q.n q.m H hn hm hCountGuard)
      τ₂ ⟨hmasked₂.1.1, hmasked₂.1.2.1⟩
  have hrep₃ : Represents "fe.lp" (flatProgramData P) τ₃ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.lp" (flatProgramData P) hrep₂ hr₃ (by
        intro suffix hsuf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
        rcases hsuf with rfl | rfl | rfl <;> decide)
  have hBuildCount₃ : τ₃.vars "build.count" = L P :=
    (hr₃.frame_var "build.count" (by decide)).trans hBuildCount₂
  have hlen : L P = r * s + r + s := flatProgramData_length P
  have hrows : τ₃.vars "fe.rows" = r := hrows₃.trans hr.symm
  have hsplit : τ₃.vars "fe.split" = s := hsplit₃.trans hs.symm
  obtain ⟨τ₄, hr₄, hout₄⟩ :=
    (writeProgramFromFlatArrayDynamic_spec P B M "fe.lp"
      hB hMB (by simpa only [← hlen] using hLB) hheight)
      τ₃ ⟨hrep₃, hrows, hsplit,
        by simpa only [hlen] using hBuildCount₃⟩
  have hmaskNoWriteWhole :
      (SpernerQPTightMaskBuildRAM.buildMask maskSelector).NoWrite := by
    simp [SpernerQPTightMaskBuildRAM.buildMask,
      Lib.Fill.put, Com.NoWrite, hmaskNoWrite]
  have hbuildNoWrite :
      (Lax109476Proofs.RamBuildVector.build "fe.lp" datumSelector).NoWrite :=
    SpernerQPPaddedKKTBuildWriteRAM.build_noWrite datumSelector hdatumNoWrite
  refine ⟨τ₄, ?_, ?_⟩
  · have hr₁' : Run B
        (SpernerQPTightMaskBuildRAM.buildMask maskSelector)
        σ τ₁ ((maskCost + 11) * N q + 6) := hr₁
    have hr₂' : Run B
        (Lax109476Proofs.RamBuildVector.build "fe.lp" datumSelector)
        τ₁ τ₂ ((datumCost + 56) * L P + 26) := hr₂
    have hr₄' : Run B (writeProgramFromFlatArrayDynamic "fe.lp")
        τ₃ τ₄ (35 * L P + 12) := by
      simpa only [hlen] using hr₄
    have hrun := hr₁'.seq (hr₂'.seq (hr₃.seq hr₄'))
    simpa only [prepareAndWriteDynamic] using
      hrun.mono
        (K' := (maskCost + 11) * N q + (datumCost + 91) * L P + 144)
        (by exact le_of_eq (by ring))
  · change τ₄.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram P
    rw [hout₄, hr₃.out_eq (by decide :
      SpernerQPPaddedKKTParserCountsRAM.initializeCounts.NoWrite),
      hr₂.out_eq hbuildNoWrite,
      hr₁.out_eq hmaskNoWriteWhole]

end FairDivision.FE.SpernerQPPaddedKKTMaskBuildWriteDynamicRAM
