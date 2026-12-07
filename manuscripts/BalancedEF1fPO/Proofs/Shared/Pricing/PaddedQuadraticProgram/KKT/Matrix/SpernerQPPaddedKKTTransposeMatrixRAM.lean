import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientEntryRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import Mathlib.Tactic

/-!
# Transposed literal FE coefficient in stationarity rows

A stationarity multiplier column contributes the transpose of the
original FE constraint matrix.  This adapter subtracts the primal
coordinate offset, puts the resulting base-row number and local
stationarity coordinate into the existing coefficient selector, and
returns the exact rational entry.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTTransposeMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

def selectTranspose : Com :=
  .seq (.assign "base.row"
      (.sub (.var "base.unsplitCol") (.var "padded.V")))
    (.seq (.assign "base.col" (.var "padded.local"))
      SpernerQPBaseCoefficientEntryRAM.selectBaseEntry)

theorem selectTranspose_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (j : Fin (q.n + (q.m + q.n)))
    (c : ℕ)
    (hRows : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B) (hcB : c < B)
    (hVB : q.n + (q.m + q.n) < B)
    (hVc : q.n + (q.m + q.n) ≤ c)
    (hCr : c - (q.n + (q.m + q.n)) <
      spernerQPRowCount q.n q.m)
    (hEntryB : q.n + q.m +
      SpernerQPBaseRowKindRAM.baseLocal q.n q.m
        (c - (q.n + (q.m + q.n))) < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = j.val ∧
        σ.vars "base.unsplitCol" = c)
      selectTranspose
      (fun _ τ => FractionOutput
        (spernerQPBaseCoefficientNumeric q.n q.m
          (c - (q.n + (q.m + q.n))) j.val) τ)
      406 := by
  let r : Fin (spernerQPRowCount q.n q.m) :=
    ⟨c - (q.n + (q.m + q.n)), hCr⟩
  have hjB : j.val < B := j.isLt.trans hVB
  have hrB : r.val < B := r.isLt.trans hRows
  intro σ ⟨hq, hend, hpad, hlocal, hcol⟩
  have heC : (Expr.var "base.unsplitCol").evalB B σ = some c := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  have hV : σ.vars "padded.V" = q.n + (q.m + q.n) := hpad.1
  have heV : (Expr.var "padded.V").evalB B σ =
      some (q.n + (q.m + q.n)) := by
    simpa only [hV] using
      (evalB_var (B := B) (σ := σ) (x := "padded.V")
        (by rw [hV]; exact hVB))
  have heSub :
      (Expr.sub (.var "base.unsplitCol") (.var "padded.V")).evalB
        B σ = some r.val := by
    apply evalB_bin heC heV
    simpa only [Bop.apply_sub, r] using hrB
  let υ := σ.setVar "base.row" r.val
  have hr₁ : Run B
      (.assign "base.row"
        (.sub (.var "base.unsplitCol") (.var "padded.V")))
      σ υ 4 := by
    simpa only [υ, Expr.size] using Run.assign heSub
  have hju : υ.vars "padded.local" = j.val := by
    simpa [υ, Env.setVar] using hlocal
  have heJ : (Expr.var "padded.local").evalB B υ =
      some j.val := by
    simpa only [hju] using
      (evalB_var (B := B) (σ := υ) (x := "padded.local")
        (by rw [hju]; exact hjB))
  let τ₁ := υ.setVar "base.col" j.val
  have hr₂ : Run B (.assign "base.col" (.var "padded.local"))
      υ τ₁ 2 := by
    simpa only [τ₁, Expr.size] using Run.assign heJ
  have hinit := hr₁.seq hr₂
  have hend₁ : Endpoints q.n q.m τ₁ := by
    rcases hend with ⟨h0, h1, h2, h3, h4, h5, h6, h7'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact (hinit.frame_var "base.e0" (by decide)).trans h0
      | exact (hinit.frame_var "base.e1" (by decide)).trans h1
      | exact (hinit.frame_var "base.e2" (by decide)).trans h2
      | exact (hinit.frame_var "base.e3" (by decide)).trans h3
      | exact (hinit.frame_var "base.e4" (by decide)).trans h4
      | exact (hinit.frame_var "base.e5" (by decide)).trans h5
      | exact (hinit.frame_var "base.e6" (by decide)).trans h6
      | exact (hinit.frame_var "base.e7" (by decide)).trans h7'
  obtain ⟨τ, hr₃, hout⟩ :=
    (SpernerQPBaseCoefficientEntryRAM.selectBaseEntry_spec
      B q.n q.m r j.val hRows h7 hjB hEntryB)
      τ₁ ⟨hend₁,
        (hinit.frame_var "fe.n" (by decide)).trans hq.1,
        (hinit.frame_var "fe.m" (by decide)).trans hq.2.1,
        by simp [τ₁, υ, Env.setVar],
        by simp [τ₁, Env.setVar]⟩
  refine ⟨τ, ?_, ?_⟩
  · have hr := hr₁.seq (hr₂.seq hr₃)
    simpa only [selectTranspose] using hr
  · simpa only [r] using hout

end FairDivision.FE.SpernerQPPaddedKKTTransposeMatrixRAM
