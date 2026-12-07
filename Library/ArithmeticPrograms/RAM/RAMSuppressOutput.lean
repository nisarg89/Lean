import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Suppressing intermediate RAM output while retaining all physical data

The RAM expression language cannot read its output tape. Replacing
each write by skip therefore preserves every scalar, array, and input
cell while keeping the initial output unchanged. It can only reduce
the bounded execution cost. This lets a source producer retain its
physical descriptor bank for a subsequent transformation without
emitting an intermediate circuit word into the final certificate.
-/

set_option autoImplicit false

namespace FairDivision.FE.RAMSuppressOutput

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def withOutput (σ : Env) (output : List ℕ) : Env := { σ with out := output }

def suppressOutput : Com → Com
  | .skip => .skip
  | .assign x e => .assign x e
  | .store a i e => .store a i e
  | .seq c d => .seq (suppressOutput c) (suppressOutput d)
  | .ite b c d => .ite b (suppressOutput c) (suppressOutput d)
  | .while b c => .while b (suppressOutput c)
  | .read x => .read x
  | .write _ => .skip

@[simp] theorem evalB_withOutput (B : ℕ) (e : Expr) (σ : Env) (output : List ℕ) :
    e.evalB B (withOutput σ output) = e.evalB B σ := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | get a i ih =>
      change (i.evalB B (withOutput σ output)).bind
        (fun k => (σ.arrs a)[k]?.bind (fit B)) = _
      rw [ih]
      rfl
  | bin op e f ihe ihf => simp [Expr.evalB, ihe, ihf]

@[simp] theorem cond_evalB_withOutput (B : ℕ) (b : Cond) (σ : Env) (output : List ℕ) :
    b.evalB B (withOutput σ output) = b.evalB B σ := by
  cases b <;> simp [Cond.evalB]

/-- Suppressing writes retains the exact physical computation and
never increases its bounded instruction count. -/
theorem suppress_bigStepB
    {B k : ℕ} {c : Com} {σ τ : Env}
    (h : BigStepB B c σ τ k) (output : List ℕ) :
    ∃ k' ≤ k, BigStepB B (suppressOutput c)
      (withOutput σ output) (withOutput τ output) k' := by
  induction h with
  | skip => exact ⟨1, le_rfl, .skip⟩
  | assign he =>
      refine ⟨_, le_rfl, ?_⟩
      simpa [suppressOutput, withOutput, Env.setVar] using
        BigStepB.assign (B := B) ((evalB_withOutput B _ _ output).trans he)
  | store hi he hk =>
      refine ⟨_, le_rfl, ?_⟩
      simpa [suppressOutput, withOutput, Env.setArr] using
        BigStepB.store (B := B)
          ((evalB_withOutput B _ _ output).trans hi)
          ((evalB_withOutput B _ _ output).trans he) hk
  | seq hc hd ihc ihd =>
      obtain ⟨kc, hkc, rc⟩ := ihc
      obtain ⟨kd, hkd, rd⟩ := ihd
      exact ⟨kc + kd, Nat.add_le_add hkc hkd, .seq rc rd⟩
  | ite_true hb hc ih =>
      obtain ⟨kc, hkc, rc⟩ := ih
      exact ⟨_, by omega, .ite_true (by simpa using hb) rc⟩
  | ite_false hb hd ih =>
      obtain ⟨kd, hkd, rd⟩ := ih
      exact ⟨_, by omega, .ite_false (by simpa using hb) rd⟩
  | while_true hb hc hw ihc ihw =>
      obtain ⟨kc, hkc, rc⟩ := ihc
      obtain ⟨kw, hkw, rw⟩ := ihw
      exact ⟨_, by omega, .while_true (by simpa using hb) rc rw⟩
  | while_false hb =>
      exact ⟨_, le_rfl, .while_false (by simpa using hb)⟩
  | read hin =>
      refine ⟨1, le_rfl, ?_⟩
      simpa [suppressOutput, withOutput, Env.setVar] using
        BigStepB.read (B := B) (by simpa [withOutput] using hin)
  | write he =>
      exact ⟨1, by omega, by simpa [suppressOutput, withOutput] using
        (BigStepB.skip (B := B) (σ := withOutput _ output))⟩

/-- Public form preserving the original cost bound. -/
theorem suppress_run
    {B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) :
    Run B (suppressOutput c) σ (withOutput τ σ.out) K := by
  obtain ⟨k, hk, hStep⟩ := h
  obtain ⟨k', hk', hQuiet⟩ := suppress_bigStepB hStep σ.out
  refine ⟨k', hk'.trans hk, ?_⟩
  simpa [withOutput] using hQuiet

end FairDivision.FE.RAMSuppressOutput
