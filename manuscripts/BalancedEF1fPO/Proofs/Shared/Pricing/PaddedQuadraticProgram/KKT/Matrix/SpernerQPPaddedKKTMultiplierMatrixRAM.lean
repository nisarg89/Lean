import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Matrix.SpernerQPPaddedKKTUnitMatrixRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTSplitIndexRAM
import Lax109476Proofs.RamPadSelector
import Mathlib.Tactic

/-!
# Concrete multiplier-nonnegativity matrix entry

Only multiplier columns have a nonzero coefficient, and that coefficient
is the local row/column Kronecker unit.  The primal-coordinate column
branch emits exact zero.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTMultiplierMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE
open SpernerQPPaddedKKTRowEndpointsRAM

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0

def selectMultiplierEntry : Com :=
  .ite (.lt (.var "base.unsplitCol") (.var "padded.V"))
    zero SpernerQPPaddedKKTUnitMatrixRAM.positiveUnit

theorem selectMultiplierEntry_spec (B : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (r : Fin (spernerQPRowCount q.n q.m))
    (c : Fin (SpernerQPPaddedKKTSplitIndexRAM.unsplitCount q.n q.m))
    (hU : SpernerQPPaddedKKTSplitIndexRAM.unsplitCount
      q.n q.m < B) (h1 : 1 < B) :
    Spec B
      (fun σ => PaddedEndpoints q.n q.m σ ∧
        σ.vars "padded.local" = r.val ∧
        σ.vars "base.unsplitCol" = c.val)
      selectMultiplierEntry
      (fun _ τ => FractionOutput
        (if c.val < q.n + (q.m + q.n) then 0
        else if r.val = c.val - (q.n + (q.m + q.n))
          then (1 : ℚ) else 0) τ)
      26 := by
  have hcB : c.val < B := c.isLt.trans hU
  have hVB : q.n + (q.m + q.n) < B := by
    dsimp [SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU
    omega
  have hrB : r.val < B := r.isLt.trans (by
    dsimp only [SpernerQPPaddedKKTSplitIndexRAM.unsplitCount] at hU
    omega)
  intro σ ⟨hpad, hlocal, hcol⟩
  have hec : (Expr.var "base.unsplitCol").evalB B σ =
      some c.val := by
    simpa only [hcol] using
      (evalB_var (B := B) (σ := σ) (x := "base.unsplitCol")
        (by rw [hcol]; exact hcB))
  have heV : (Expr.var "padded.V").evalB B σ =
      some (q.n + (q.m + q.n)) := by
    simpa only [hpad.1, baseVars] using
      (evalB_var (B := B) (σ := σ) (x := "padded.V")
        (by rw [hpad.1]; exact hVB))
  by_cases hcv : c.val < q.n + (q.m + q.n)
  · obtain ⟨τ, hr, hout⟩ :=
      (Lax109476Proofs.RamPadSelector.constantFraction_spec
        B 0 h1 (by omega)) σ True.intro
    have hc : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some true := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectMultiplierEntry, zero] using
        (Run.ite_true hc hr).mono (K' := 26)
          (by simp only [Cond.size, Expr.size] <;> omega)
    · simpa [hcv] using hout
  · obtain ⟨τ, hr, hout⟩ :=
      (SpernerQPPaddedKKTUnitMatrixRAM.positiveUnit_spec
        B r.val c.val (q.n + (q.m + q.n))
        h1 hrB hcB hVB (by omega))
        σ ⟨hlocal, hcol, by simpa only [baseVars] using hpad.1⟩
    have hc : (Cond.lt (.var "base.unsplitCol")
        (.var "padded.V")).evalB B σ = some false := by
      simpa [hcv] using evalB_condLt hec heV
    refine ⟨τ, ?_, ?_⟩
    · simpa only [selectMultiplierEntry] using
        (Run.ite_false hc hr).mono (K' := 26)
          (by simp only [Cond.size, Expr.size] <;> omega)
    · simpa [hcv] using hout

end FairDivision.FE.SpernerQPPaddedKKTMultiplierMatrixRAM
