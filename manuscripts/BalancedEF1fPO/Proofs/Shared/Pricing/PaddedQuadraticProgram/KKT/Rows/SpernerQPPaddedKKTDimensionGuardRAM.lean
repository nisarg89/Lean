import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadHeaderRAM
import Lax808846Proofs.Tactic

/-!
# Machine guard for the FE query dimensions

The decoded FE query checks `n`, `m`, and `n*m` against the physical
remaining input length before parsing dependent vectors.  The multiplication
is evaluated only after the first two checks; with both dimensions below
the physical length, a quadratic word bound suffices to evaluate it even on
malformed inputs.  This file stages the successful branch first.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def checkDimensions : Com :=
  .ite (.lt (.var "input.remaining") (.var "fe.n"))
    (.assign "input.valid" (.lit 0))
    (.ite (.lt (.var "input.remaining") (.var "fe.m"))
      (.assign "input.valid" (.lit 0))
      (.ite (.lt (.var "input.remaining")
          (.mul (.var "fe.n") (.var "fe.m")))
        (.assign "input.valid" (.lit 0)) .skip))

theorem checkDimensions_valid_spec (B n m r : ℕ)
    (hrB : r < B) (hnB : n < B) (hmB : m < B)
    (hn : n ≤ r) (hm : m ≤ r) (hnm : n * m ≤ r) :
    Spec B
      (fun σ => σ.vars "input.remaining" = r ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkDimensions
      (fun σ τ => τ = σ)
      100 := by
  rintro σ ⟨hr, hσn, hσm⟩
  have hnmB : n * m < B := hnm.trans_lt hrB
  have hreadR : (Expr.var "input.remaining").evalB B σ = some r :=
    by simpa only [hr] using
      (evalB_var (B := B) (σ := σ) (x := "input.remaining")
        (by rw [hr]; exact hrB))
  have hreadN : (Expr.var "fe.n").evalB B σ = some n :=
    by simpa only [hσn] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by rw [hσn]; exact hnB))
  have hreadM : (Expr.var "fe.m").evalB B σ = some m :=
    by simpa only [hσm] using
      (evalB_var (B := B) (σ := σ) (x := "fe.m")
        (by rw [hσm]; exact hmB))
  have hmul : (Expr.mul (.var "fe.n") (.var "fe.m")).evalB B σ =
      some (n * m) := by
    apply evalB_bin hreadN hreadM
    simpa only [Bop.apply_mul] using hnmB
  have hfirst :
      (Cond.lt (.var "input.remaining") (.var "fe.n")).evalB B σ =
        some false := by
    simpa [hr, hσn, show ¬r < n by omega] using
      evalB_condLt hreadR hreadN
  have hsecond :
      (Cond.lt (.var "input.remaining") (.var "fe.m")).evalB B σ =
        some false := by
    simpa [hr, hσm, show ¬r < m by omega] using
      evalB_condLt hreadR hreadM
  have hthird :
      (Cond.lt (.var "input.remaining")
        (.mul (.var "fe.n") (.var "fe.m"))).evalB B σ =
        some false := by
    simpa [hr, show ¬r < n * m by omega] using
      evalB_condLt hreadR hmul
  have hrun :=
    Run.ite_false (c := Com.assign "input.valid" (.lit 0))
      hfirst
      (Run.ite_false (c := Com.assign "input.valid" (.lit 0))
        hsecond
        (Run.ite_false
          (c := Com.assign "input.valid" (.lit 0))
          hthird Run.skip))
  refine ⟨σ, ?_, rfl⟩
  simpa only [checkDimensions] using
    (hrun.mono (K' := 100) (by decide))

end FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM
