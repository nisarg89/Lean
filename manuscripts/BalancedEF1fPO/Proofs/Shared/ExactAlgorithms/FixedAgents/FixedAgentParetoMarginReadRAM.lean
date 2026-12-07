import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoMarginRAM
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Counted random-access read of the optimal Pareto gain margin

The Lax certificate parser stores the primal and dual vectors in one
represented rational array. The gain coordinate's numeric index is
held in one register, so the same fixed command handles every item
count. This leaf loads that coordinate and writes its positivity bit.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Set the generic rational-array index, load one canonical rational,
and write its positive/nonpositive bit. -/
def rationalParetoReadMarginPositive (source : String) : Com :=
  .seq (.assign "vec.i" (.var "fe.margin.index"))
    (.seq (loadLeft source) rationalParetoEmitPositiveLeft)

/-- Exactly one represented coordinate is tested, with a fixed
twenty-one-instruction budget. -/
theorem rationalParetoReadMarginPositive_spec
    (B : ℕ) (source : String) (qs : List ℚ) (i : ℕ)
    (hi : i < qs.length)
    (hB : 1 < B) (hiB : i < B)
    (hnB : qs[i].num.natAbs < B)
    (hdB : qs[i].den < B) :
    Spec B
      (fun σ => Represents source qs σ ∧
        σ.vars "fe.margin.index" = i)
      (rationalParetoReadMarginPositive source)
      (fun σ τ =>
        τ.out = σ.out ++ [if 0 < qs[i] then 1 else 0])
      21 := by
  intro σ ⟨hRep, hIndex⟩
  let υ := σ.setVar "vec.i" i
  have hEval : (Expr.var "fe.margin.index").evalB B σ = some i := by
    simpa only [hIndex] using
      (evalB_var (B := B) (σ := σ)
        (x := "fe.margin.index") (by rw [hIndex]; exact hiB))
  have hAssign : Run B
      (.assign "vec.i" (.var "fe.margin.index")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign hEval
  have hRepυ : Represents source qs υ := by
    simpa [υ, Represents] using hRep
  obtain ⟨ω, hLoad, hLeft⟩ :=
    (loadLeft_spec B source qs i hi hB hiB hnB hdB)
      υ ⟨hRepυ, by simp [υ]⟩
  obtain ⟨τ, hEmit, hOut⟩ :=
    (rationalParetoEmitPositiveLeft_spec B qs[i] hB hnB)
      ω hLeft
  refine ⟨τ, ?_, ?_⟩
  · simpa [rationalParetoReadMarginPositive] using
      hAssign.seq (hLoad.seq hEmit)
  · change τ.out = σ.out ++ [if 0 < qs[i] then 1 else 0]
    rw [hOut, hLoad.out_eq (by simp [loadLeft, Com.NoWrite]), hAssign.out_eq (by decide)]

end FairDivision.FE
