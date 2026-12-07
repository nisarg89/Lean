import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPTightMaskBuildRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTBuildWriteRAM
import Mathlib.Tactic

/-!
# Costed active-mask construction followed by exact LP input emission

This composition leaves two local arithmetic obligations explicit: one
selector returns the rational slack-test bit for a numbered FE row, and
another returns the exact flat padded-KKT LP datum. Both selectors are
uniform IMP+ commands; the counted loops and canonical LP writer are
fully costed here.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTMaskBuildWriteRAM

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

def prepareAndWrite (maskSelector datumSelector : Com)
    (r s : ℕ) : Com :=
  .seq (SpernerQPTightMaskBuildRAM.buildMask maskSelector)
    (.seq
      (Lax109476Proofs.RamBuildVector.build "fe.lp" datumSelector)
      (writeProgramFromFlatArray "fe.lp" r s))

theorem prepareAndWrite_spec {r s : ℕ}
    (q : SpernerQPPaddedKKTQuery) (P : Program ℚ r s)
    (B M maskCost datumCost : ℕ)
    (maskSelector datumSelector : Com)
    (hB : 1 < B) (hNB : N q < B) (hLB : L P < B)
    (hMB : M < B)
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
      (prepareAndWrite maskSelector datumSelector r s)
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram P)
      ((maskCost + 11) * N q +
        (datumCost + 91) * L P + 44) := by
  intro σ ⟨hq, hMaskLen, hMaskCount, hLPExt, hBuildCount⟩
  obtain ⟨τ₁, hr₁, hq₁, hmask₁, _⟩ :=
    (SpernerQPTightMaskBuildRAM.buildMask_spec
      B maskCost q maskSelector hB hNB hmaskSelector)
      σ ⟨hq, hMaskLen, hMaskCount⟩
  have hLPExt₁ : Extents "fe.lp" (L P) τ₁ :=
    extents_frame hr₁ "fe.lp" (L P) hLPExt (by
      intro suffix hs
      have h := hmaskLP suffix hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      all_goals simp [SpernerQPTightMaskBuildRAM.buildMask,
        Lib.Fill.put, Com.warrs, h]
      all_goals exact h)
  have hBuildCount₁ : τ₁.vars "build.count" = L P :=
    (hr₁.frame_var "build.count" (by
      simp [SpernerQPTightMaskBuildRAM.buildMask,
        Lib.Fill.put, Com.wvars, hmaskCount])).trans hBuildCount
  obtain ⟨τ₂, hr₂, hout₂⟩ :=
    (SpernerQPPaddedKKTBuildWriteRAM.buildAndWrite_spec
      q P B M datumCost datumSelector hB hLB hMB hheight
      hdatumSelector hdatumIndex hdatumCount hdatumLP
      hdatumNoWrite)
      τ₁ ⟨⟨hq₁, hmask₁⟩, hLPExt₁, hBuildCount₁⟩
  have hmaskBuildNoWrite :
      (SpernerQPTightMaskBuildRAM.buildMask maskSelector).NoWrite := by
    simp [SpernerQPTightMaskBuildRAM.buildMask,
      Lib.Fill.put, Com.NoWrite, hmaskNoWrite]
  refine ⟨τ₂, ?_, ?_⟩
  · change Run B (SpernerQPTightMaskBuildRAM.buildMask maskSelector) σ τ₁
      ((maskCost + 11) * N q + 6) at hr₁
    change Run B
      (.seq (Lax109476Proofs.RamBuildVector.build "fe.lp" datumSelector)
        (writeProgramFromFlatArray "fe.lp" r s)) τ₁ τ₂
      ((datumCost + 91) * L P + 38) at hr₂
    have hr := hr₁.seq hr₂
    simpa only [prepareAndWrite] using hr.mono
      (K' := (maskCost + 11) * N q + (datumCost + 91) * L P + 44)
      (by omega)
  · change τ₂.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram P
    rw [hout₂, hr₁.out_eq hmaskBuildNoWrite]

end FairDivision.FE.SpernerQPPaddedKKTMaskBuildWriteRAM
