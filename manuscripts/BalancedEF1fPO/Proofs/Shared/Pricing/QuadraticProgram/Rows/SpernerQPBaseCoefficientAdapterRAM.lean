import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientEntryRAM
import Mathlib.Tactic

/-!
# Two-register adapter for a literal FE row coefficient

Padded primal, tight, and transposed stationarity matrix branches all
need the same exact base coefficient with different source registers.
This fixed adapter copies those two indices, then invokes the existing
400-step eight-family coefficient selector.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBaseCoefficientAdapterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPBaseRowKindRAM

def selectAt (rowSource colSource : String) : Com :=
  .seq (.assign "base.row" (.var rowSource))
    (.seq (.assign "base.col" (.var colSource))
      SpernerQPBaseCoefficientEntryRAM.selectBaseEntry)

theorem selectAt_spec (B n m : ℕ)
    (r : Fin (spernerQPRowCount n m)) (c : ℕ)
    (rowSource colSource : String)
    (hRows : spernerQPRowCount n m < B)
    (h7 : 7 < B) (hColB : c < B)
    (hEntryB : n + m + baseLocal n m r.val < B)
    (hDistinct : colSource ≠ "base.row") :
    Spec B
      (fun σ => Endpoints n m σ ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m ∧
        σ.vars rowSource = r.val ∧ σ.vars colSource = c)
      (selectAt rowSource colSource)
      (fun _ τ => FractionOutput
        (spernerQPBaseCoefficientNumeric n m r.val c) τ)
      404 := by
  intro σ ⟨hend, hn, hm, hrow, hcol⟩
  have hrB : r.val < B := r.isLt.trans hRows
  have heRow : (Expr.var rowSource).evalB B σ = some r.val := by
    simpa only [hrow] using
      (evalB_var (B := B) (σ := σ) (x := rowSource)
        (by rw [hrow]; exact hrB))
  let υ := σ.setVar "base.row" r.val
  have hr₁ : Run B (.assign "base.row" (.var rowSource)) σ υ 2 := by
    simpa only [υ, Expr.size] using Run.assign heRow
  have hcolυ : υ.vars colSource = c := by
    simpa [υ, Env.setVar, hDistinct] using hcol
  have heCol : (Expr.var colSource).evalB B υ = some c := by
    simpa only [hcolυ] using
      (evalB_var (B := B) (σ := υ) (x := colSource)
        (by rw [hcolυ]; exact hColB))
  let τ₁ := υ.setVar "base.col" c
  have hr₂ : Run B (.assign "base.col" (.var colSource))
      υ τ₁ 2 := by
    simpa only [τ₁, Expr.size] using Run.assign heCol
  have hinit := hr₁.seq hr₂
  have hend₁ : Endpoints n m τ₁ := by
    rcases hend with ⟨h0, h1, h2, h3, h4, h5, h6, h7'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact (hinit.frame_var "base.e0" (by simp [Com.wvars])).trans h0
      | exact (hinit.frame_var "base.e1" (by simp [Com.wvars])).trans h1
      | exact (hinit.frame_var "base.e2" (by simp [Com.wvars])).trans h2
      | exact (hinit.frame_var "base.e3" (by simp [Com.wvars])).trans h3
      | exact (hinit.frame_var "base.e4" (by simp [Com.wvars])).trans h4
      | exact (hinit.frame_var "base.e5" (by simp [Com.wvars])).trans h5
      | exact (hinit.frame_var "base.e6" (by simp [Com.wvars])).trans h6
      | exact (hinit.frame_var "base.e7" (by simp [Com.wvars])).trans h7'
  obtain ⟨τ, hr₃, hout⟩ :=
    (SpernerQPBaseCoefficientEntryRAM.selectBaseEntry_spec
      B n m r c hRows h7 hColB hEntryB)
      τ₁ ⟨hend₁,
        (hinit.frame_var "fe.n" (by simp [Com.wvars])).trans hn,
        (hinit.frame_var "fe.m" (by simp [Com.wvars])).trans hm,
        by simp [τ₁, υ, Env.setVar],
        by simp [τ₁, Env.setVar]⟩
  refine ⟨τ, ?_, hout⟩
  have hr := hr₁.seq (hr₂.seq hr₃)
  simpa only [selectAt] using hr

end FairDivision.FE.SpernerQPBaseCoefficientAdapterRAM
