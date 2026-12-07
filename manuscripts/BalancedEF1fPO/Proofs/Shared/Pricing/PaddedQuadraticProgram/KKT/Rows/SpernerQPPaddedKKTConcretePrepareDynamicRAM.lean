import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTConcretePrepareRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskBuildWriteDynamicRAM
import Mathlib.Tactic

/-!
# Concrete uniform FE padded-KKT LP preparation command

The mask and datum selectors are the concrete FE commands. The writer
recomputes dimensions after the datum loop and then emits them from
registers. Thus `prepareConcreteDynamic` has one syntax tree for all
input dimensions.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTConcretePrepareDynamicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q
private def P (q : SpernerQPPaddedKKTQuery) :
    Program ℚ (R q) (S q) :=
  spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
      q.x q.D q.C)

def prepareConcreteDynamic : Com :=
  SpernerQPPaddedKKTMaskBuildWriteDynamicRAM.prepareAndWriteDynamic
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum

theorem prepareConcreteDynamic_spec (B H M T : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hH : 1 ≤ H) (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam (4 * H ^ 5))
    (hxi : ∀ j, Height (q.x.xi j) M)
    (hprice : ∀ g, Height (q.x.price g) M)
    (hvalue : ∀ i : Fin (N q), Height
      (spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val)) M)
    (hb : ∀ i : Fin (N q), Height
      (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w i.val) M)
    (hDB : q.D < B) (hCB : q.C < B)
    (hRowsB : N q < B) (hFlatB : L q < B)
    (h7 : 7 < B)
    (hCountGuard : 100 * (H + 4) ^ 2 < B)
    (hRhsWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hWord : 2 * M ^ 2 + 3 < B)
    (hMaskNum : ∀ i : Fin (N q),
      (SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs < B)
    (hMaskGuard : 0 < q.D → 0 < q.C →
      ∀ i : Fin (N q),
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        ((SpernerQPTightMaskOneRowRAM.slack q i).num.natAbs + 1) +
        3 < B)
    (hMaskDen : ∀ i : Fin (N q),
      (SpernerQPTightMaskOneRowRAM.slack q i).den < B)
    (hEntry : ∀ r : Fin (N q),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B)
    (hTB : T < B)
    (hheight : ∀ a ∈ flatProgramData (P q), Height a T) :
    Spec B
      (fun σ => q.Represented σ ∧
        (σ.arrs "fe.mask").length = N q ∧
        σ.vars "mask.count" = N q ∧
        Extents "fe.lp" (flatProgramData (P q)).length σ ∧
        σ.vars "build.count" = (flatProgramData (P q)).length)
      prepareConcreteDynamic
      (fun σ τ => τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram (P q))
      ((SpernerQPConcreteMaskBitTotalRAM.maskCostTotal H M + 11) * N q +
        (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H + 91) *
          (flatProgramData (P q)).length + 144) := by
  have hLen : (flatProgramData (P q)).length = L q := by
    have h := SpernerQPPaddedKKTConcreteBuildRAM.concrete_flat_length q
    change (flatProgramData (P q)).length = L q at h
    exact h
  have hMaskFrame :=
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal_frame
  have hDatumFrame :=
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum_frame
  apply SpernerQPPaddedKKTMaskBuildWriteDynamicRAM.prepareAndWriteDynamic_spec
    q (P q) B H T
    (SpernerQPConcreteMaskBitTotalRAM.maskCostTotal H M)
    (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H)
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum
    (by omega) hn hm hCountGuard hRowsB
    (by
      change (flatProgramData (P q)).length < B
      rw [hLen]
      exact hFlatB)
    hTB rfl rfl hheight
  · exact SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal_spec
      B H M q hH hn hρ hw hv hM₀ hxi hprice hvalue hb
      hRowsB h7 hDB hCB hRhsWord hWord
      hMaskNum hMaskDen hMaskGuard
  · intro i
    have hi : i.val < L q := by
      rw [← hLen]
      exact i.isLt
    let j : Fin (L q) := ⟨i.val, hi⟩
    intro σ ⟨hmask, hindex, hcount⟩
    obtain ⟨τ, hr, hmaskτ, hout⟩ :=
      (SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum_spec
        B H q j hH hn hm hρ hw hv hM₀ hlam
        hFlatB h7 hCountGuard hRhsWord hEntry)
        σ ⟨hmask, hindex,
          by
            change σ.vars "build.count" = L q
            change σ.vars "build.count" = (flatProgramData (P q)).length at hcount
            exact hcount.trans hLen⟩
    have hval : q.numericDatum i.val =
        (flatProgramData (P q)).get i := by
      have h := SpernerQPPaddedKKTConcreteBuildRAM.numericDatum_eq_flat_get q i
      change q.numericDatum i.val = (flatProgramData (P q)).get i at h
      exact h
    refine ⟨τ, hr, hmaskτ, ?_⟩
    simpa only [j, hval] using hout
  · exact hMaskFrame.1
  · exact hMaskFrame.2.1
  · exact hMaskFrame.2.2
  · exact hDatumFrame.1
  · exact hDatumFrame.2.1
  · exact hDatumFrame.2.2.1
  · exact hDatumFrame.2.2.2

end FairDivision.FE.SpernerQPPaddedKKTConcretePrepareDynamicRAM
