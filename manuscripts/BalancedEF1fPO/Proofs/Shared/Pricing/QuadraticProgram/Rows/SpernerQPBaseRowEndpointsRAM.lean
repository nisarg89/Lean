import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPRowNumericLayout
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost endpoint calculation for all eight FE QP row families

The selector computes each interval endpoint once. Every intermediate
value is at most the total fixed QP row count, so one uniform RAM word
bound suffices, including empty row families.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPBaseRowEndpointsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE

/-- Endpoints after the dual rectangle and each of seven bound families. -/
def initializeBaseEndpoints : Com :=
  .seq (.assign "base.e0" (.mul (.var "fe.n") (.var "fe.m")))
  (.seq (.assign "base.e1" (.add (.var "base.e0") (.var "fe.n")))
  (.seq (.assign "base.e2" (.add (.var "base.e1") (.var "fe.n")))
  (.seq (.assign "base.e3" (.add (.var "base.e2") (.var "fe.m")))
  (.seq (.assign "base.e4" (.add (.var "base.e3") (.var "fe.m")))
  (.seq (.assign "base.e5" (.add (.var "base.e4") (.var "fe.n")))
  (.seq (.assign "base.e6" (.add (.var "base.e5") (.var "fe.n")))
        (.assign "base.e7" (.add (.var "base.e6") (.var "fe.n")))))))))

def Endpoints (n m : ℕ) (σ : Env) : Prop :=
  σ.vars "base.e0" = n * m ∧
  σ.vars "base.e1" = n * m + n ∧
  σ.vars "base.e2" = n * m + 2 * n ∧
  σ.vars "base.e3" = n * m + 2 * n + m ∧
  σ.vars "base.e4" = n * m + 2 * n + 2 * m ∧
  σ.vars "base.e5" = n * m + 3 * n + 2 * m ∧
  σ.vars "base.e6" = n * m + 4 * n + 2 * m ∧
  σ.vars "base.e7" = spernerQPRowCount n m

theorem initializeBaseEndpoints_spec (B n m : ℕ)
    (hB : spernerQPRowCount n m < B)
    (hnB : n < B) (hmB : m < B) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧ σ.vars "fe.m" = m)
      initializeBaseEndpoints
      (fun _ τ => Endpoints n m τ ∧
        τ.vars "fe.n" = n ∧ τ.vars "fe.m" = m)
      64 := by
  have h0 : n * m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h1 : n * m + n < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h2 : n * m + 2 * n < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h3 : n * m + 2 * n + m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h4 : n * m + 2 * n + 2 * m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h5 : n * m + 3 * n + 2 * m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  have h6 : n * m + 4 * n + 2 * m < B := by
    dsimp [spernerQPRowCount] at hB
    omega
  rintro σ ⟨hn, hm⟩
  -- Each of these eight unchanged assignments costs four. Naming the
  -- successive states avoids normalizing the entire accumulated context.
  have hVar (ρ : Env) (x : String) (v : ℕ) (hValue : ρ.vars x=v) (hBound : v<B) :
      (Expr.var x).evalB B ρ=some v := by
    simpa only [hValue] using
      (evalB_var (B := B) (σ := ρ) (x := x) (by rw [hValue]; exact hBound))
  let σ0:=σ.setVar "base.e0" (n*m)
  let σ1:=σ0.setVar "base.e1" (n*m+n)
  let σ2:=σ1.setVar "base.e2" (n*m+n+n)
  let σ3:=σ2.setVar "base.e3" (n*m+n+n+m)
  let σ4:=σ3.setVar "base.e4" (n*m+n+n+m+m)
  let σ5:=σ4.setVar "base.e5" (n*m+n+n+m+m+n)
  let σ6:=σ5.setVar "base.e6" (n*m+n+n+m+m+n+n)
  let σ7:=σ6.setVar "base.e7" (n*m+n+n+m+m+n+n+n)
  have r0 : Run B (.assign "base.e0" (.mul (.var "fe.n") (.var "fe.m"))) σ σ0 4 := by
    apply Run.assign
    exact evalB_bin (op := .mul)
      (hVar σ "fe.n" (n) (by simp [Env.setVar,hn,hm]) (by omega))
      (hVar σ "fe.m" m (by simp [Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_mul]
        exact h0)
  have r1 : Run B (.assign "base.e1" (.add (.var "base.e0") (.var "fe.n"))) σ0 σ1 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ0 "base.e0" (n*m) (by simp [σ0,Env.setVar,hn,hm]) (by omega))
      (hVar σ0 "fe.n" n (by simp [σ0,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r2 : Run B (.assign "base.e2" (.add (.var "base.e1") (.var "fe.n"))) σ1 σ2 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ1 "base.e1" (n*m+n) (by simp [σ0,σ1,Env.setVar,hn,hm]) (by omega))
      (hVar σ1 "fe.n" n (by simp [σ0,σ1,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r3 : Run B (.assign "base.e3" (.add (.var "base.e2") (.var "fe.m"))) σ2 σ3 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ2 "base.e2" (n*m+n+n) (by simp [σ0,σ1,σ2,Env.setVar,hn,hm]) (by omega))
      (hVar σ2 "fe.m" m (by simp [σ0,σ1,σ2,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r4 : Run B (.assign "base.e4" (.add (.var "base.e3") (.var "fe.m"))) σ3 σ4 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ3 "base.e3" (n*m+n+n+m) (by simp [σ0,σ1,σ2,σ3,Env.setVar,hn,hm]) (by omega))
      (hVar σ3 "fe.m" m (by simp [σ0,σ1,σ2,σ3,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r5 : Run B (.assign "base.e5" (.add (.var "base.e4") (.var "fe.n"))) σ4 σ5 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ4 "base.e4" (n*m+n+n+m+m) (by simp [σ0,σ1,σ2,σ3,σ4,Env.setVar,hn,hm]) (by omega))
      (hVar σ4 "fe.n" n (by simp [σ0,σ1,σ2,σ3,σ4,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r6 : Run B (.assign "base.e6" (.add (.var "base.e5") (.var "fe.n"))) σ5 σ6 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ5 "base.e5" (n*m+n+n+m+m+n) (by simp [σ0,σ1,σ2,σ3,σ4,σ5,Env.setVar,hn,hm]) (by omega))
      (hVar σ5 "fe.n" n (by simp [σ0,σ1,σ2,σ3,σ4,σ5,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have r7 : Run B (.assign "base.e7" (.add (.var "base.e6") (.var "fe.n"))) σ6 σ7 4 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ6 "base.e6" (n*m+n+n+m+m+n+n) (by simp [σ0,σ1,σ2,σ3,σ4,σ5,σ6,Env.setVar,hn,hm]) (by omega))
      (hVar σ6 "fe.n" n (by simp [σ0,σ1,σ2,σ3,σ4,σ5,σ6,Env.setVar,hn,hm]) (by omega))
      (by
        simp only [Bop.apply_add]
        have hLast:=hB
        dsimp only [spernerQPRowCount] at hLast
        omega)
  have hRun:=r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7)))))))
  refine ⟨σ7,?_,?_,?_,?_⟩
  · simpa only [initializeBaseEndpoints] using hRun.mono (K' := 64) (by decide)
  all_goals simp [Endpoints,σ7,σ6,σ5,σ4,σ3,σ2,σ1,σ0,Env.setVar,hn,hm,spernerQPRowCount] <;> omega


end FairDivision.FE.SpernerQPBaseRowEndpointsRAM
