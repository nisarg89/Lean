import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTConcretePrepareDynamicRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPConcreteMaskOperandHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPConcreteMaskWordCap
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTEntryWordGuard
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTInputHeight
import ArithmeticPrograms.LinearProgramming.LaxProgramFlatDataHeight
import Mathlib.Tactic

/-!
# Uniform FE padded-KKT LP preparation from ordinary input heights

All row-local Height and index premises of the concrete mask/data
writer are discharged from the FE query values and the approximate
QP point. The remaining word bounds are explicit polynomials of the
input and coordinate height parameters and the fixed LP dimensions.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareFromInputDynamicRAM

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
private def M (H X : ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap H X
private def P (q : SpernerQPPaddedKKTQuery) :
    Program ℚ (R q) (S q) :=
  spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
      q.x q.D q.C)

/-- The dimension-independent concrete preparation theorem has only input-value
Height and uniform RAM word-cap premises. -/
theorem prepare_from_input_dynamic_spec (B H X : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hH : 1 ≤ H) (hX : 1 ≤ X)
    (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam H)
    (hxi : ∀ j, Height (q.x.xi j) X)
    (hprice : ∀ g, Height (q.x.price g) X)
    (hDB : q.D < B) (hCB : q.C < B)
    (hFlatB : L q < B) (h7 : 7 < B)
    (hCountGuard : 100 * (H + 4) ^ 2 < B)
    (hRhsWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hLPWord : 4 * H ^ 6 < B)
    (hAddWord : 2 * M H X ^ 2 + 3 < B)
    (hMaskWord : 0 < q.D → 0 < q.C →
      2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
        (2 * M H X ^ 2 + 1) + 3 < B) :
    Spec B
      (fun σ => q.Represented σ ∧
        (σ.arrs "fe.mask").length = N q ∧
        σ.vars "mask.count" = N q ∧
        Extents "fe.lp" (flatProgramData (P q)).length σ ∧
        σ.vars "build.count" = (flatProgramData (P q)).length)
      (SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic)
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (P q))
      ((SpernerQPConcreteMaskBitTotalRAM.maskCostTotal H (M H X) + 11) * N q +
        (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H + 91) *
          (flatProgramData (P q)).length + 144) := by
  have hRowsB : N q < B := by
    have hpadded : R q < B := by
      dsimp [L] at hFlatB
      omega
    dsimp [R, N, spernerQPPaddedKKTRowCount] at *
    omega
  have hEntry : ∀ r : Fin (N q),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B := by
    intro r
    exact SpernerQPPaddedKKTEntryWordGuard.entry_guard_of_flat_count
      q.n q.m B hFlatB r
  have hLamBound : Height q.lam (4 * H ^ 5) := by
    have hp : H ≤ H ^ 5 := by
      calc
        H = H * 1 := by omega
        _ ≤ H * H ^ 4 :=
          Nat.mul_le_mul_left H (Nat.one_le_pow 4 H hH)
        _ = H ^ 5 := by ring
    exact height_mono _ hlam (by omega)
  have hValue : ∀ i : Fin (N q), Height
      (spernerQPRowValueByKind q.x
        (SpernerQPBaseRowKindRAM.baseKind q.n q.m i.val)
        (SpernerQPBaseRowKindRAM.baseLocal q.n q.m i.val))
      (M H X) := by
    intro i
    exact SpernerQPConcreteMaskOperandHeight.row_value_height
      q H X hH hX hxi hprice i
  have hBound : ∀ i : Fin (N q), Height
      (spernerQPBaseUpperRhsNumeric
        q.v q.rho q.M₀ q.w i.val) (M H X) := by
    intro i
    exact SpernerQPConcreteMaskOperandHeight.upper_rhs_height
      q H X hH hX hn hm hv hρ hM₀ hlam hw i
  obtain ⟨hMaskNum, hMaskDen, hMaskGuard⟩ :=
    SpernerQPConcreteMaskWordCap.total_mask_word_guards
      q H X B hH hX hn hm hv hρ hM₀ hlam hw
      hxi hprice hAddWord hMaskWord
  obtain ⟨hA, hb, hc⟩ :=
    spernerQPPaddedKKTProgram_data_height
      q.v q.rho q.M₀ q.lam q.w
      (spernerQPPaddedDetectedMask
        q.v q.rho q.M₀ q.w q.x q.D q.C)
      H hH hn hm hv hρ hM₀ hlam hw
  have hData : ∀ a ∈ flatProgramData (P q),
      Height a (4 * H ^ 6) := by
    exact flatProgramData_height (P q) (4 * H ^ 6)
      hA hb hc
  have hXM : X ≤ M H X := by
    dsimp [M,SpernerQPConcreteMaskOperandHeight.operandCap]
    have hx : X ≤ X+4*H^6 := by omega
    exact hx.trans (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (X+4*H^6)])
  exact SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic_spec
    B H (M H X) (4 * H ^ 6) q
    hH hn hm hρ hw hv hM₀ hLamBound
    (fun i => height_mono _ (hxi i) hXM) (fun g => height_mono _ (hprice g) hXM)
    hValue hBound hDB hCB
    hRowsB hFlatB h7 hCountGuard hRhsWord hAddWord
    hMaskNum hMaskGuard hMaskDen hEntry hLPWord hData

end FairDivision.FE.SpernerQPPaddedKKTPrepareFromInputDynamicRAM
