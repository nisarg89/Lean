import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryMemory
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientAdapterRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete primal-family unsplit KKT matrix entry

Primal-coordinate columns carry the literal FE row coefficient;
multiplier columns carry zero.  The base coefficient adapter supplies
the exact eight-family value when the column lies before the primal
coordinate boundary.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTPrimalMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

def selectPrimalEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    (SpernerQPBaseCoefficientAdapterRAM.selectAt
      "padded.local" "base.unsplitCol")
    zero

theorem selectPrimalEntry_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m))
    (hRows : spernerQPRowCount q.n q.m < B)
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B)
    (h7 : 7 < B)
    (hEntryB : q.n + q.m +
      SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B) :
    Spec B
      (fun σ => q.Represented σ ∧ Endpoints q.n q.m σ ∧
        PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val ∧
        σ.vars "base.unsplitCol" = c.val)
      selectPrimalEntry
      (fun _ τ => FractionOutput
        (if c.val < q.n + (q.m + q.n) then
          spernerQPBaseCoefficientNumeric q.n q.m r.val c.val
        else 0) τ)
      408 := by
  have h1 : 1 < B := by omega
  have hcB : c.val < B := c.isLt.trans hU
  have hVB : q.n + (q.m + q.n) < B := by
    dsimp [SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU
    omega
  intro σ ⟨hq, hend, hpad, hlocal, hcol⟩
  have hV : σ.vars "padded.V" = q.n + (q.m + q.n) := hpad.1
  have hec : (Expr.var "base.unsplitCol").evalB B σ =
      some c.val := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  have heV : (Expr.var "padded.V").evalB B σ =
      some (q.n + (q.m + q.n)) := by
    simpa only [hV] using
      (evalB_var (B := B) (σ := σ) (x := "padded.V")
        (by rw [hV]; exact hVB))
  by_cases hcv : c.val < q.n + (q.m + q.n)
  · obtain ⟨τ, hr, hout⟩ :=
      (SpernerQPBaseCoefficientAdapterRAM.selectAt_spec
        B q.n q.m r c.val "padded.local" "base.unsplitCol"
        hRows h7 hcB hEntryB (by decide))
        σ ⟨hend, hq.1, hq.2.1, hlocal, hcol⟩
    have hc : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some true := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectPrimalEntry] using
        (Run.ite_true hc hr).mono (K' := 408)
          (by simp only [Cond.size, Expr.size]; omega)
    · simpa [hcv] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    have hc : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some false := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectPrimalEntry, zero] using
        (Run.ite_false hc hr).mono (K' := 408)
          (by simp only [Cond.size, Expr.size]; omega)
    · simpa [hcv] using hout

end FairDivision.FE.SpernerQPPaddedKKTPrimalMatrixRAM
