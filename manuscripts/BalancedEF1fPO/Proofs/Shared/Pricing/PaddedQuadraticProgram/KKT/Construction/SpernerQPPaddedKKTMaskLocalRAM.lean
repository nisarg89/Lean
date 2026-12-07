import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskFlatDataBuilder
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericMatrix
import Mathlib.Tactic

/-!
# Costed mask read at a classified local FE row

The row-family selector puts the local base-row number in
`padded.local`; this adapter copies it to the mask read index and
returns the exact zero-or-one bit while retaining the FE query and base
row endpoints.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTMaskLocalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def readLocalMask : Com :=
  .seq (.assign "base.maskIndex" (.var "padded.local"))
    SpernerQPPaddedKKTMaskReadRAM.readMaskBit

theorem maskNumeric_eq_detected (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m)) :
    q.maskNumeric r.val =
      spernerQPDetectedTightMask q.v q.rho q.M₀ q.w
        q.x q.D q.C r := by
  unfold SpernerQPPaddedKKTQuery.maskNumeric
  have hlen : r.val <
      (spernerQPDetectedTightMaskWord
        q.v q.rho q.M₀ q.w q.x q.D q.C).length := by
    simpa [spernerQPDetectedTightMaskWord] using r.isLt
  rw [List.getD_eq_getElem _ _ hlen]
  simp [spernerQPDetectedTightMaskWord, List.getElem_ofFn]

theorem readLocalMask_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (hB : 1 < B) (hrowB : spernerQPRowCount q.n q.m < B) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Endpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val)
      readLocalMask
      (fun _ τ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q τ ∧
        Endpoints q.n q.m τ ∧
        τ.vars "padded.local" = r.val ∧
        τ.vars "base.mask" = if q.maskNumeric r.val then 1 else 0)
      5 := by
  intro σ ⟨⟨hq, hmask⟩, hend, hlocal⟩
  have hrB : r.val < B := r.isLt.trans hrowB
  have heval : (Expr.var "padded.local").evalB B σ = some r.val := by
    simpa only [hlocal] using
      (evalB_var (B := B) (σ := σ) (x := "padded.local")
        (by rw [hlocal]; exact hrB))
  let υ := σ.setVar "base.maskIndex" r.val
  have hr₁ : Run B (.assign "base.maskIndex" (.var "padded.local"))
      σ υ 2 := by
    simpa only [υ, Expr.size] using Run.assign heval
  have hmaskυ : SpernerQPPaddedKKTMaskReadRAM.MaskRepresented q υ := by
    simpa [SpernerQPPaddedKKTMaskReadRAM.MaskRepresented,
      υ, Env.setVar] using hmask
  obtain ⟨τ, hr₂, hmaskτ, _, hbit⟩ :=
    (SpernerQPPaddedKKTMaskReadRAM.readMaskBit_spec
      B q r hB hrB)
      υ ⟨hmaskυ, by simp [υ, Env.setVar]⟩
  have hr := hr₁.seq hr₂
  have hqτ : q.Represented τ :=
    q.represented_frame hq hr
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hendτ : Endpoints q.n q.m τ := by
    rcases hend with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact (hr.frame_var "base.e0" (by decide)).trans h0
      | exact (hr.frame_var "base.e1" (by decide)).trans h1
      | exact (hr.frame_var "base.e2" (by decide)).trans h2
      | exact (hr.frame_var "base.e3" (by decide)).trans h3
      | exact (hr.frame_var "base.e4" (by decide)).trans h4
      | exact (hr.frame_var "base.e5" (by decide)).trans h5
      | exact (hr.frame_var "base.e6" (by decide)).trans h6
      | exact (hr.frame_var "base.e7" (by decide)).trans h7
  have hlocalτ : τ.vars "padded.local" = r.val :=
    (hr.frame_var "padded.local" (by decide)).trans hlocal
  refine ⟨τ, by simpa only [readLocalMask] using hr,
    ⟨hqτ, hmaskτ⟩, hendτ, hlocalτ, ?_⟩
  simpa [maskNumeric_eq_detected q r] using hbit

end FairDivision.FE.SpernerQPPaddedKKTMaskLocalRAM
