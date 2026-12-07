import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPConcreteMaskBitTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTConcreteBuildRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskBuildWriteRAM
import Mathlib.Tactic

/-!
# Concrete FE active-mask and padded-KKT LP tape preparation

Both generic builder selectors are now fixed IMP+ commands: one row
slack/threshold bit and one flat matrix/RHS/objective datum. This
composition emits exactly the canonical rational LP encoding passed to
the exact LP solver. The explicit numerical guards remain to be
instantiated by the final polynomial input-size theorem.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTConcretePrepareRAM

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

def prepareConcrete (q : SpernerQPPaddedKKTQuery) : Com :=
  SpernerQPPaddedKKTMaskBuildWriteRAM.prepareAndWrite
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum
    (R q) (S q)


/-- Exact costed composition of the detected-mask loop, the fully
concrete flat-datum loop, and the canonical LP tape writer. -/
theorem prepareConcrete_spec (B H M T : ℕ)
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
      (prepareConcrete q)
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (P q))
      ((SpernerQPConcreteMaskBitTotalRAM.maskCostTotal H M + 11) * N q +
        (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H + 91) *
          (flatProgramData (P q)).length + 44) := by
  have hLen : (flatProgramData (P q)).length = L q := by
    exact SpernerQPPaddedKKTConcreteBuildRAM.concrete_flat_length q
  have hMaskFrame :=
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal_frame
  have hDatumFrame :=
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum_frame
  apply SpernerQPPaddedKKTMaskBuildWriteRAM.prepareAndWrite_spec
    q (P q) B T
    (SpernerQPConcreteMaskBitTotalRAM.maskCostTotal H M)
    (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H)
    SpernerQPConcreteMaskBitTotalRAM.selectConcreteMaskBitTotal
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum
    (by omega) hRowsB (by
      change (flatProgramData (P q)).length < B
      rw [hLen]
      exact hFlatB)
    hTB hheight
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
            rw [hLen] at hcount
            exact hcount⟩
    have hval : q.numericDatum i.val =
        (flatProgramData (P q)).get i := by
      exact SpernerQPPaddedKKTConcreteBuildRAM.numericDatum_eq_flat_get q i
    refine ⟨τ, hr, hmaskτ, ?_⟩
    simpa only [j, hval] using hout
  · exact hMaskFrame.1
  · exact hMaskFrame.2.1
  · exact hMaskFrame.2.2
  · exact hDatumFrame.1
  · exact hDatumFrame.2.1
  · exact hDatumFrame.2.2.1
  · exact hDatumFrame.2.2.2

end FairDivision.FE.SpernerQPPaddedKKTConcretePrepareRAM
