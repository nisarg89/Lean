import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskWordBridge
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# One costed read from the fixed FE active-row mask

A Boolean mask is stored as a zero-or-one natural array in literal QP row
order. This fixed IMP+ read returns the bit selected by `base.maskIndex`.
The module isolates mask access from the arithmetic that constructs the
mask and from the six KKT row-family coefficient cases.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTMaskReadRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

def bitWord (xs : List Bool) : List ℕ :=
  xs.map (fun b => if b then 1 else 0)

def MaskRepresented (q : SpernerQPPaddedKKTQuery) (σ : Env) : Prop :=
  σ.arrs "fe.mask" =
    bitWord (spernerQPDetectedTightMaskWord
      q.v q.rho q.M₀ q.w q.x q.D q.C)

def readMaskBit : Com :=
  .assign "base.mask" (.get "fe.mask" (.var "base.maskIndex"))

theorem readMaskBit_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (spernerQPRowCount q.n q.m))
    (hB : 1 < B)
    (hiB : i.val < B) :
    Spec B
      (fun σ => MaskRepresented q σ ∧
        σ.vars "base.maskIndex" = i.val)
      readMaskBit
      (fun _ τ => MaskRepresented q τ ∧
        τ.vars "base.maskIndex" = i.val ∧
        τ.vars "base.mask" =
          if spernerQPDetectedTightMask q.v q.rho q.M₀ q.w
            q.x q.D q.C i then 1 else 0)
      3 := by
  let mask := spernerQPDetectedTightMaskWord
    q.v q.rho q.M₀ q.w q.x q.D q.C
  have hlen : mask.length = spernerQPRowCount q.n q.m :=
    spernerQPDetectedTightMaskWord_length q.v q.rho q.M₀ q.w q.x q.D q.C
  have hi : i.val < (bitWord mask).length := by
    simpa [bitWord, hlen] using i.isLt
  have hread : (bitWord mask).getD i.val 0 =
      if spernerQPDetectedTightMask q.v q.rho q.M₀ q.w
        q.x q.D q.C i then 1 else 0 := by
    rw [List.getD_eq_getElem _ _ hi]
    simp [bitWord, mask, spernerQPDetectedTightMaskWord,
      List.getElem_ofFn]
  have hvalueB : (bitWord mask).getD i.val 0 < B := by
    rw [hread]
    split_ifs <;> omega
  rintro σ ⟨hmask, hindex⟩
  have hmask' : σ.arrs "fe.mask" = bitWord mask := hmask
  have eIndex : (Expr.var "base.maskIndex").evalB B σ = some i.val := by
    simpa only [hindex] using
      (evalB_var (B := B) (σ := σ) (x := "base.maskIndex")
        (by rw [hindex]; exact hiB))
  have eGet : (Expr.get "fe.mask" (.var "base.maskIndex")).evalB B σ =
      some ((bitWord mask).getD i.val 0) := by
    apply evalB_get eIndex ?_ hvalueB
    rw [hmask', List.getD_eq_getElem _ _ hi]
    exact List.getElem?_eq_getElem hi
  let τ := σ.setVar "base.mask" ((bitWord mask).getD i.val 0)
  have hr : Run B readMaskBit σ τ 3 := by
    simpa only [readMaskBit, τ, Expr.size] using
      (Run.assign (x := "base.mask") eGet)
  refine ⟨τ, hr, ?_, ?_, ?_⟩
  · exact hmask
  · simp [τ, Env.setVar, hindex]
  · simpa [τ, Env.setVar] using hread

end FairDivision.FE.SpernerQPPaddedKKTMaskReadRAM
