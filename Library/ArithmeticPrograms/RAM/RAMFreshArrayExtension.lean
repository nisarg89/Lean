import Lax808846Proofs.Reasoning
import Lax808846Proofs.Frame
import Mathlib.Tactic

/-!
# Adding fresh zero-memory banks to an existing physical RAM producer

A fixed command cannot observe or change arrays absent from its
syntactic read/write footprint. Supplying extra physical banks at
initialization therefore preserves its execution and cost exactly.
This transports an existing source producer into the larger memory
layout needed by its subsequent fanout transformation.
-/

set_option autoImplicit false

namespace FairDivision.FE.RAMFreshArrayExtension

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def expressionArrays : Expr → List String
  | .lit _ => []
  | .var _ => []
  | .get a i => a :: expressionArrays i
  | .bin _ e f => expressionArrays e ++ expressionArrays f

def conditionArrays : Cond → List String
  | .eq e f => expressionArrays e ++ expressionArrays f
  | .lt e f => expressionArrays e ++ expressionArrays f

def commandArrays : Com → List String
  | .skip => []
  | .assign _ e => expressionArrays e
  | .store a i e => a :: (expressionArrays i ++ expressionArrays e)
  | .seq c d => commandArrays c ++ commandArrays d
  | .ite b c d => conditionArrays b ++ commandArrays c ++ commandArrays d
  | .while b c => conditionArrays b ++ commandArrays c
  | .read _ => []
  | .write e => expressionArrays e

def extendArrays (names : List String) (fresh : String → List ℕ) (σ : Env) : Env :=
  { σ with arrs := fun a => if a ∈ names then fresh a else σ.arrs a }

@[simp] theorem extend_var (names : List String) (fresh : String → List ℕ)
    (σ : Env) (x : String) : (extendArrays names fresh σ).vars x = σ.vars x := rfl
@[simp] theorem extend_inp (names : List String) (fresh : String → List ℕ)
    (σ : Env) : (extendArrays names fresh σ).inp = σ.inp := rfl
@[simp] theorem extend_out (names : List String) (fresh : String → List ℕ)
    (σ : Env) : (extendArrays names fresh σ).out = σ.out := rfl

@[simp] theorem extend_setVar (names : List String) (fresh : String → List ℕ)
    (σ : Env) (x : String) (v : ℕ) :
    extendArrays names fresh (σ.setVar x v) = (extendArrays names fresh σ).setVar x v := by
  rfl

theorem extend_setArr (names : List String) (fresh : String → List ℕ)
    (σ : Env) (a : String) (i v : ℕ) (ha : a ∉ names) :
    extendArrays names fresh (σ.setArr a i v) =
      (extendArrays names fresh σ).setArr a i v := by
  apply Env.ext
  · rfl
  · funext b
    by_cases hb : b = a
    · subst b
      simp [extendArrays, Env.setArr, ha]
    · simp [extendArrays, Env.setArr, hb]
  · rfl
  · rfl

/-- Expression reads are unchanged when all new banks are fresh for
that expression's physical array footprint. -/
theorem expression_evalB_extend
    (B : ℕ) (e : Expr) (names : List String) (fresh : String → List ℕ) (σ : Env)
    (hFresh : ∀ a ∈ expressionArrays e, a ∉ names) :
    e.evalB B (extendArrays names fresh σ) = e.evalB B σ := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | get a i ih =>
      have ha : a ∉ names := hFresh a (by simp [expressionArrays])
      have hi := ih (fun b hb => hFresh b (by simp [expressionArrays, hb]))
      change (i.evalB B (extendArrays names fresh σ)).bind
        (fun k => ((extendArrays names fresh σ).arrs a)[k]?.bind (fit B)) = _
      rw [hi]
      simp only [extendArrays, if_neg ha]
      rfl
  | bin op e f ihe ihf =>
      have he := ihe (fun a ha => hFresh a (by simp [expressionArrays, ha]))
      have hf := ihf (fun a ha => hFresh a (by simp [expressionArrays, ha]))
      simp [Expr.evalB, he, hf]

theorem condition_evalB_extend
    (B : ℕ) (b : Cond) (names : List String) (fresh : String → List ℕ) (σ : Env)
    (hFresh : ∀ a ∈ conditionArrays b, a ∉ names) :
    b.evalB B (extendArrays names fresh σ) = b.evalB B σ := by
  cases b with
  | eq e f =>
      simp only [Cond.evalB]
      rw [expression_evalB_extend B e names fresh σ
        (fun a ha => hFresh a (by simp [conditionArrays, ha])),
        expression_evalB_extend B f names fresh σ
        (fun a ha => hFresh a (by simp [conditionArrays, ha]))]
  | lt e f =>
      simp only [Cond.evalB]
      rw [expression_evalB_extend B e names fresh σ
        (fun a ha => hFresh a (by simp [conditionArrays, ha])),
        expression_evalB_extend B f names fresh σ
        (fun a ha => hFresh a (by simp [conditionArrays, ha]))]

/-- Extending an execution with fresh banks retains the exact bounded
instruction count, variables, and tapes. -/
theorem extend_bigStepB
    {B k : ℕ} {c : Com} {σ τ : Env}
    (h : BigStepB B c σ τ k)
    (names : List String) (fresh : String → List ℕ)
    (hFresh : ∀ a ∈ commandArrays c, a ∉ names) :
    BigStepB B c (extendArrays names fresh σ) (extendArrays names fresh τ) k := by
  induction h with
  | skip => exact .skip
  | assign he =>
      simpa [extend_setVar] using
        BigStepB.assign (B := B)
          ((expression_evalB_extend B _ names fresh _ hFresh).trans he)
  | @store σ a i e k v hi he hk =>
      have ha : a ∉ names := hFresh a (by simp [commandArrays])
      have hi' := (expression_evalB_extend B _ names fresh _
        (fun a hmem => hFresh a (by simp [commandArrays, hmem]))).trans hi
      have he' := (expression_evalB_extend B _ names fresh _
        (fun a hmem => hFresh a (by simp [commandArrays, hmem]))).trans he
      simpa [extend_setArr names fresh _ _ _ _ ha] using
        BigStepB.store hi' he' (by simpa [extendArrays, ha] using hk)
  | seq hc hd ihc ihd =>
      exact .seq
        (ihc (fun a ha => hFresh a (by simp [commandArrays, ha])))
        (ihd (fun a ha => hFresh a (by simp [commandArrays, ha])))
  | ite_true hb hc ih =>
      exact .ite_true
        ((condition_evalB_extend B _ names fresh _
          (fun a ha => hFresh a (by simp [commandArrays, ha]))).trans hb)
        (ih (fun a ha => hFresh a (by simp [commandArrays, ha])))
  | ite_false hb hd ih =>
      exact .ite_false
        ((condition_evalB_extend B _ names fresh _
          (fun a ha => hFresh a (by simp [commandArrays, ha]))).trans hb)
        (ih (fun a ha => hFresh a (by simp [commandArrays, ha])))
  | while_true hb hc hw ihc ihw =>
      exact .while_true
        ((condition_evalB_extend B _ names fresh _
          (fun a ha => hFresh a (by simp [commandArrays, ha]))).trans hb)
        (ihc (fun a ha => hFresh a (by simp [commandArrays, ha])))
        (ihw hFresh)
  | while_false hb =>
      exact .while_false
        ((condition_evalB_extend B _ names fresh _
          (fun a ha => hFresh a (by simp [commandArrays, ha]))).trans hb)
  | read hin =>
      simpa [extendArrays, Env.setVar] using
        BigStepB.read (B := B) (by simpa [extendArrays] using hin)
  | write he =>
      simpa [extendArrays] using BigStepB.write
        ((expression_evalB_extend B _ names fresh _ hFresh).trans he)

theorem extend_run
    {B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) (names : List String) (fresh : String → List ℕ)
    (hFresh : ∀ a ∈ commandArrays c, a ∉ names) :
    Run B c (extendArrays names fresh σ) (extendArrays names fresh τ) K := by
  obtain ⟨k, hk, hStep⟩ := h
  exact ⟨k, hk, extend_bigStepB hStep names fresh hFresh⟩

end FairDivision.FE.RAMFreshArrayExtension
