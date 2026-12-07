import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTDimensionGuardRAM
import Lax808846Proofs.Tactic

/-!
# Short-circuit rejection of oversized FE query dimensions

These branches never evaluate the product `n*m`.  The physical input length
therefore guards multiplication even when either dimension header is an
arbitrarily large binary word.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem checkDimensions_reject_large_n_spec (B n m r : ℕ)
    (hrB : r < B) (hnB : n < B) (hrn : r < n) :
    Spec B
      (fun σ => σ.vars "input.remaining" = r ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkDimensions
      (fun σ τ => τ = σ.setVar "input.valid" 0)
      100 := by
  rintro σ ⟨hr, hσn, _⟩
  have hreadR : (Expr.var "input.remaining").evalB B σ = some r :=
    by simpa only [hr] using
      (evalB_var (B := B) (σ := σ) (x := "input.remaining")
        (by rw [hr]; exact hrB))
  have hreadN : (Expr.var "fe.n").evalB B σ = some n :=
    by simpa only [hσn] using
      (evalB_var (B := B) (σ := σ) (x := "fe.n")
        (by rw [hσn]; exact hnB))
  have hfirst :
      (Cond.lt (.var "input.remaining") (.var "fe.n")).evalB B σ =
        some true := by
    simpa [hr, hσn, hrn] using evalB_condLt hreadR hreadN
  have hzero : Run B (.assign "input.valid" (.lit 0)) σ
      (σ.setVar "input.valid" 0) 2 :=
    Run.assign (evalB_lit (by omega))
  have hrun := Run.ite_true
    (d := Com.ite (.lt (.var "input.remaining") (.var "fe.m"))
      (.assign "input.valid" (.lit 0))
      (.ite (.lt (.var "input.remaining")
        (.mul (.var "fe.n") (.var "fe.m")))
        (.assign "input.valid" (.lit 0)) .skip))
    hfirst hzero
  refine ⟨σ.setVar "input.valid" 0, ?_, rfl⟩
  simpa only [checkDimensions] using
    (hrun.mono (K' := 100) (by decide))

theorem checkDimensions_reject_large_m_spec (B n m r : ℕ)
    (hrB : r < B) (hnB : n < B) (hmB : m < B)
    (hn : n ≤ r) (hrm : r < m) :
    Spec B
      (fun σ => σ.vars "input.remaining" = r ∧
        σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      checkDimensions
      (fun σ τ => τ = σ.setVar "input.valid" 0)
      100 := by
  rintro σ ⟨hr, hσn, hσm⟩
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
  have hfirst :
      (Cond.lt (.var "input.remaining") (.var "fe.n")).evalB B σ =
        some false := by
    simpa [hr, hσn, show ¬r < n by omega] using
      evalB_condLt hreadR hreadN
  have hsecond :
      (Cond.lt (.var "input.remaining") (.var "fe.m")).evalB B σ =
        some true := by
    simpa [hr, hσm, hrm] using evalB_condLt hreadR hreadM
  have hzero : Run B (.assign "input.valid" (.lit 0)) σ
      (σ.setVar "input.valid" 0) 2 :=
    Run.assign (evalB_lit (by omega))
  have hinner := Run.ite_true
    (d := Com.ite (.lt (.var "input.remaining")
      (.mul (.var "fe.n") (.var "fe.m")))
      (.assign "input.valid" (.lit 0)) .skip)
    hsecond hzero
  have hrun := Run.ite_false
    (c := Com.assign "input.valid" (.lit 0)) hfirst hinner
  refine ⟨σ.setVar "input.valid" 0, ?_, rfl⟩
  simpa only [checkDimensions] using
    (hrun.mono (K' := 100) (by decide))

end FairDivision.FE.SpernerQPPaddedKKTDimensionGuardRAM
