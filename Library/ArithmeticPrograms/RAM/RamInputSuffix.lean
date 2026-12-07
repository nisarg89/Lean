import Lax808846Proofs.Spec

/-!
# Preserve an unread suffix through an IMP+ run

An IMP+ program sees the input tape only through `read`. Appending a
later reply to its tape therefore leaves its computation unchanged and
leaves that reply unread. This permits a precise transcript statement
for the raw FE query parser followed by the packed answer parser.
The lemma does not manufacture the answer or charge an oracle call.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamInputSuffix

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def appendInput (σ : Env) (suffix : List ℕ) : Env :=
  { σ with inp := σ.inp ++ suffix }

@[simp] theorem vars_appendInput (σ : Env) (xs : List ℕ) :
    (appendInput σ xs).vars = σ.vars := rfl

@[simp] theorem arrs_appendInput (σ : Env) (xs : List ℕ) :
    (appendInput σ xs).arrs = σ.arrs := rfl

@[simp] theorem out_appendInput (σ : Env) (xs : List ℕ) :
    (appendInput σ xs).out = σ.out := rfl

@[simp] theorem inp_appendInput (σ : Env) (xs : List ℕ) :
    (appendInput σ xs).inp = σ.inp ++ xs := rfl

theorem expr_evalB_appendInput {B : ℕ} (e : Expr)
    (σ : Env) (xs : List ℕ) :
    e.evalB B (appendInput σ xs) = e.evalB B σ := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | get _ i ih => simp only [Expr.evalB, ih, arrs_appendInput]
  | bin _ e f ihe ihf =>
      simp only [Expr.evalB, ihe, ihf]

theorem cond_evalB_appendInput {B : ℕ} (b : Cond)
    (σ : Env) (xs : List ℕ) :
    b.evalB B (appendInput σ xs) = b.evalB B σ := by
  cases b with
  | eq e f =>
      simp only [Cond.evalB, expr_evalB_appendInput]
  | lt e f =>
      simp only [Cond.evalB, expr_evalB_appendInput]

theorem bigStepB_appendInput {B : ℕ}
    {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) (suffix : List ℕ) :
    BigStepB B c (appendInput σ suffix)
      (appendInput τ suffix) k := by
  induction h with
  | skip => exact .skip
  | @assign σ x e v he =>
      simpa [appendInput, Env.setVar] using
        (BigStepB.assign (B := B) (σ := appendInput σ suffix) (x := x)
          (by simpa only [expr_evalB_appendInput] using he))
  | @store σ a i e index v hi he hk =>
      simpa [appendInput, Env.setArr] using
        (BigStepB.store (B := B) (σ := appendInput σ suffix) (a := a)
          (by simpa only [expr_evalB_appendInput] using hi)
          (by simpa only [expr_evalB_appendInput] using he)
          (by simpa only [arrs_appendInput] using hk))
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih =>
      exact .ite_true
        (by simpa only [cond_evalB_appendInput] using hb) ih
  | ite_false hb _ ih =>
      exact .ite_false
        (by simpa only [cond_evalB_appendInput] using hb) ih
  | while_true hb _ _ ih ih' =>
      exact .while_true
        (by simpa only [cond_evalB_appendInput] using hb) ih ih'
  | while_false hb =>
      exact .while_false
        (by simpa only [cond_evalB_appendInput] using hb)
  | @read σ x v rest hread =>
      have hnext : (appendInput σ suffix).inp =
          v :: (rest ++ suffix) := by
        simp [appendInput, hread]
      simpa [appendInput, Env.setVar, hread] using
        (BigStepB.read (B := B) (x := x) hnext)
  | @write σ e v he =>
      simpa [appendInput] using
        (BigStepB.write (B := B) (σ := appendInput σ suffix)
          (by simpa only [expr_evalB_appendInput] using he))

theorem run_appendInput {B : ℕ}
    {c : Com} {σ τ : Env} {K : ℕ}
    (h : Run B c σ τ K) (suffix : List ℕ) :
    Run B c (appendInput σ suffix)
      (appendInput τ suffix) K := by
  obtain ⟨k, hk, hstep⟩ := h
  exact ⟨k, hk, bigStepB_appendInput hstep suffix⟩

end FairDivision.Optimization.RamInputSuffix
