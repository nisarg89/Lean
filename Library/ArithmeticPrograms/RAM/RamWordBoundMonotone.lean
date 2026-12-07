import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Monotonicity of the IMP+ machine word bound

A successful bounded evaluation/run remains successful when the word
bound increases. This lets the raw FE parser, proved at its own input
height, be composed with a selected rational LP reply whose words may
require a larger common bound.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamWordBoundMonotone

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem fit_mono {B C v : ℕ} (hBC : B ≤ C)
    (h : fit B v = some v) : fit C v = some v := by
  exact fit_self ((fit_eq_some.mp h).2.trans_le hBC)

theorem expr_evalB_mono {B C : ℕ} (hBC : B ≤ C)
    {e : Expr} {σ : Env} {v : ℕ}
    (h : e.evalB B σ = some v) :
    e.evalB C σ = some v := by
  induction e generalizing v with
  | lit n =>
      change fit B n = some v at h
      obtain ⟨rfl, hlt⟩ := fit_eq_some.mp h
      exact fit_self (hlt.trans_le hBC)
  | var x =>
      change fit B (σ.vars x) = some v at h
      obtain ⟨rfl, hlt⟩ := fit_eq_some.mp h
      exact fit_self (hlt.trans_le hBC)
  | get a i ih =>
      simp only [Expr.evalB, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨k, hk, u, hu, hv⟩ := h
      refine ⟨k, ih hk, u, hu, ?_⟩
      obtain ⟨rfl, hlt⟩ := fit_eq_some.mp hv
      exact fit_self (hlt.trans_le hBC)
  | bin op e f ihe ihf =>
      simp only [Expr.evalB, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, hx, y, hy, hv⟩ := h
      exact ⟨x, ihe hx, y, ihf hy, by
        obtain ⟨rfl, hlt⟩ := fit_eq_some.mp hv
        exact fit_self (hlt.trans_le hBC)⟩

theorem cond_evalB_mono {B C : ℕ} (hBC : B ≤ C)
    {c : Cond} {σ : Env} {r : Bool}
    (h : c.evalB B σ = some r) :
    c.evalB C σ = some r := by
  cases c with
  | eq e f =>
      simp only [Cond.evalB, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h ⊢
      obtain ⟨x, hx, y, hy, hr⟩ := h
      exact ⟨x, expr_evalB_mono hBC hx,
        y, expr_evalB_mono hBC hy, hr⟩
  | lt e f =>
      simp only [Cond.evalB, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h ⊢
      obtain ⟨x, hx, y, hy, hr⟩ := h
      exact ⟨x, expr_evalB_mono hBC hx,
        y, expr_evalB_mono hBC hy, hr⟩

theorem bigStepB_mono {B C : ℕ} (hBC : B ≤ C)
    {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) :
    BigStepB C c σ τ k := by
  induction h with
  | skip => exact .skip
  | assign he => exact .assign (expr_evalB_mono hBC he)
  | store hi he hk =>
      exact .store (expr_evalB_mono hBC hi)
        (expr_evalB_mono hBC he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hc _ ih =>
      exact .ite_true (cond_evalB_mono hBC hc) ih
  | ite_false hc _ ih =>
      exact .ite_false (cond_evalB_mono hBC hc) ih
  | while_true hc _ _ ih ih' =>
      exact .while_true (cond_evalB_mono hBC hc) ih ih'
  | while_false hc =>
      exact .while_false (cond_evalB_mono hBC hc)
  | read hin => exact .read hin
  | write he => exact .write (expr_evalB_mono hBC he)

theorem run_mono_bound {B C : ℕ} (hBC : B ≤ C)
    {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) : Run C c σ τ K := by
  obtain ⟨k, hk, hstep⟩ := h
  exact ⟨k, hk, bigStepB_mono hBC hstep⟩

end FairDivision.Optimization.RamWordBoundMonotone
