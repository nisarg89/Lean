import Lax808846Proofs.Reasoning

/-!
# Monotonicity of bounded IMP+ executions in the word-value bound

The imported IMP+ library refines every expression and machine step by
requiring intermediate natural values to remain below a bound `B`.
Increasing that bound preserves the same execution and the same cost.
This small general lemma lets a mathematical proof choose a convenient
concrete bound and the later uniform RAM simulation choose a power of
two without replaying the whole algorithm proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace IMPWordBoundMonotone

open Lax808846Proofs.Imp
open Lax808846Proofs.Reasoning

private theorem fit_mono
    {B C v u : ℕ} (hBC : B ≤ C)
    (h : fit B v = some u) :
    fit C v = some u := by
  obtain ⟨rfl, hv⟩ := fit_eq_some.mp h
  exact fit_self (hv.trans_le hBC)

/-- A successful bounded expression evaluation remains successful at
every larger bound, with the same numeric result. -/
theorem Expr.evalB_monoBound
    {B C : ℕ} (hBC : B ≤ C)
    {e : Expr} {σ : Env} {v : ℕ}
    (h : e.evalB B σ = some v) :
    e.evalB C σ = some v := by
  induction e generalizing v with
  | lit n =>
      exact fit_mono hBC h
  | var x =>
      exact fit_mono hBC h
  | get a i ih =>
      simp only [Expr.evalB] at h ⊢
      obtain ⟨k, hk, hrest⟩ :=
        Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, hfit⟩ :=
        Option.bind_eq_some_iff.mp hrest
      have hk' := ih hk
      have hfit' := fit_mono hBC hfit
      simp only [hk', Option.bind_some, hu]
      exact hfit'
  | bin op e f ihe ihf =>
      simp only [Expr.evalB] at h ⊢
      obtain ⟨m, hm, hrest⟩ :=
        Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, hfit⟩ :=
        Option.bind_eq_some_iff.mp hrest
      rw [ihe hm, ihf hn]
      exact fit_mono hBC hfit

/-- A bounded branch or loop condition retains its Boolean value at a
larger bound. -/
theorem Cond.evalB_monoBound
    {B C : ℕ} (hBC : B ≤ C)
    {b : Cond} {σ : Env} {r : Bool}
    (h : b.evalB B σ = some r) :
    b.evalB C σ = some r := by
  cases b with
  | eq e f =>
      simp only [Cond.evalB] at h ⊢
      obtain ⟨m, hm, hrest⟩ :=
        Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, hr⟩ :=
        Option.map_eq_some_iff.mp hrest
      rw [Expr.evalB_monoBound hBC hm,
        Expr.evalB_monoBound hBC hn]
      simpa only [Option.bind_some, Option.map_some, hr] using congrArg some hr
  | lt e f =>
      simp only [Cond.evalB] at h ⊢
      obtain ⟨m, hm, hrest⟩ :=
        Option.bind_eq_some_iff.mp h
      obtain ⟨n, hn, hr⟩ :=
        Option.map_eq_some_iff.mp hrest
      rw [Expr.evalB_monoBound hBC hm,
        Expr.evalB_monoBound hBC hn]
      simpa only [Option.bind_some, Option.map_some, hr] using congrArg some hr

/-- Every bounded IMP+ derivation is the same derivation at any larger
word-value bound. Its instruction count is unchanged. -/
theorem BigStepB.monoBound
    {B C : ℕ} (hBC : B ≤ C)
    {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) :
    BigStepB C c σ τ k := by
  induction h with
  | skip => exact .skip
  | assign he =>
      exact .assign (Expr.evalB_monoBound hBC he)
  | store hi he hk =>
      exact .store
        (Expr.evalB_monoBound hBC hi)
        (Expr.evalB_monoBound hBC he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih =>
      exact .ite_true
        (Cond.evalB_monoBound hBC hb) ih
  | ite_false hb _ ih =>
      exact .ite_false
        (Cond.evalB_monoBound hBC hb) ih
  | while_true hb _ _ ih ih' =>
      exact .while_true
        (Cond.evalB_monoBound hBC hb) ih ih'
  | while_false hb =>
      exact .while_false
        (Cond.evalB_monoBound hBC hb)
  | read hread => exact .read hread
  | write he =>
      exact .write (Expr.evalB_monoBound hBC he)

/-- The public costed `Run` contract can be widened to a power-of-two
word bound without changing its output or time allowance. -/
theorem Run.monoBound
    {B C : ℕ} (hBC : B ≤ C)
    {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) :
    Run C c σ τ K := by
  obtain ⟨k, hk, hstep⟩ := h
  exact ⟨k, hk, BigStepB.monoBound hBC hstep⟩

end IMPWordBoundMonotone
end FairDivision.FE.Hardness
