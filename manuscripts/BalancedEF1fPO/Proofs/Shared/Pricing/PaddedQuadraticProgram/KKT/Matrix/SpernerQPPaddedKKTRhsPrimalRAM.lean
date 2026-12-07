import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseRhsSelectorRAM
import Mathlib.Tactic

/-!
# Concrete primal-family padded-KKT RHS producer

A primal padded row reuses the literal FE eight-family base RHS
selector after copying its local row number.  This leaf carries its
valuation and rational word-height premises unchanged.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRhsPrimalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM

def selectPrimalRhs : Com :=
  .seq (.assign "base.row" (.var "padded.local"))
    SpernerQPBaseRhsSelectorRAM.selectBaseRhs

theorem selectPrimalRhs_spec (B H : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ i, Height (q.w i) H)
    (hv : ∀ i g, Height (q.v i g) H)
    (hM₀ : Height q.M₀ H)
    (hRowB : spernerQPRowCount q.n q.m < B)
    (h7 : 7 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val)
      selectPrimalRhs
      (fun _ τ => q.Represented τ ∧
        FractionOutput
          (spernerQPBaseUpperRhsNumeric q.v q.rho q.M₀ q.w r.val) τ)
      (360 * (4 * H ^ 5).size + 622) := by
  intro σ ⟨hq, hend, hlocal⟩
  have hlocalB : r.val < B := r.isLt.trans hRowB
  have heval : (Expr.var "padded.local").evalB B σ = some r.val := by
    simpa only [hlocal] using
      (evalB_var (B := B) (σ := σ) (x := "padded.local")
        (by rw [hlocal]; exact hlocalB))
  let υ := σ.setVar "base.row" r.val
  have hr₁ : Run B (.assign "base.row" (.var "padded.local"))
      σ υ 2 := by
    simpa only [υ, Expr.size] using Run.assign heval
  have hqυ : q.Represented υ :=
    q.represented_frame hq hr₁
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> decide)
      (by
        intro a ha suffix hs
        change a ++ suffix ∉ ([] : List String)
        simp)
  have hendυ : Endpoints q.n q.m υ := by
    simpa [Endpoints, υ, Env.setVar] using hend
  obtain ⟨τ, hr₂, hqτ, hout⟩ :=
    (SpernerQPBaseRhsSelectorRAM.selectBaseRhs_spec
      B H q r hH hn hρ hw hv hM₀ hRowB h7 hWord)
      υ ⟨hqυ, hendυ, by simp [υ, Env.setVar]⟩
  refine ⟨τ, ?_, hqτ, hout⟩
  have hr := hr₁.seq hr₂
  simpa only [selectPrimalRhs] using
    (hr.mono (K' := 360 * (4 * H ^ 5).size + 622) (by omega))

end FairDivision.FE.SpernerQPPaddedKKTRhsPrimalRAM
