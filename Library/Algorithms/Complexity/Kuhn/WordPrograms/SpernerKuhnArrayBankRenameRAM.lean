import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Exact array-bank renaming of existing IMP commands

Vertical neighbors need a larger candidate bank than their source cell.
Renaming a command lets the already proved coordinate, validity and word
writer implementations operate on that separate bank. This module proves
renaming directly from each bounded operational-semantics constructor. It
preserves the exact source cost and introduces no semantic transfer premise.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnArrayBankRenameRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Move each array name through the given bijection; scalars and tapes are
untouched. -/
def environment (names : Equiv.Perm String) (σ : Env) : Env where
  vars := σ.vars
  arrs := fun a => σ.arrs (names.symm a)
  inp := σ.inp
  out := σ.out

def expression (names : Equiv.Perm String) : Expr → Expr
  | .lit v => .lit v
  | .var x => .var x
  | .get a i => .get (names a) (expression names i)
  | .bin op e f => .bin op (expression names e) (expression names f)

def condition (names : Equiv.Perm String) : Cond → Cond
  | .eq e f => .eq (expression names e) (expression names f)
  | .lt e f => .lt (expression names e) (expression names f)

def command (names : Equiv.Perm String) : Com → Com
  | .skip => .skip
  | .assign x e => .assign x (expression names e)
  | .store a i e => .store (names a) (expression names i) (expression names e)
  | .seq c d => .seq (command names c) (command names d)
  | .ite b c d => .ite (condition names b) (command names c) (command names d)
  | .while b c => .while (condition names b) (command names c)
  | .read x => .read x
  | .write e => .write (expression names e)

@[simp] theorem environment_symm (names : Equiv.Perm String) (σ : Env) :
    environment names (environment names.symm σ) = σ := by
  cases σ
  simp [environment]

@[simp] theorem environment_setVar (names : Equiv.Perm String) (σ : Env) (x : String) (v : ℕ) :
    environment names (σ.setVar x v) = (environment names σ).setVar x v := rfl

@[simp] theorem environment_setArr (names : Equiv.Perm String) (σ : Env)
    (a : String) (i v : ℕ) :
    environment names (σ.setArr a i v) = (environment names σ).setArr (names a) i v := by
  apply Env.ext
  · rfl
  · funext b
    simp [environment,Env.setArr,Equiv.symm_apply_eq]
  · rfl
  · rfl

@[simp] theorem expression_size (names : Equiv.Perm String) (e : Expr) :
    (expression names e).size = e.size := by
  induction e <;> simp_all [expression,Expr.size]

@[simp] theorem condition_size (names : Equiv.Perm String) (b : Cond) :
    (condition names b).size = b.size := by
  cases b <;> simp [condition,Cond.size]

@[simp] theorem expression_evalB (names : Equiv.Perm String) (e : Expr) (B : ℕ) (σ : Env) :
    (expression names e).evalB B (environment names σ) = e.evalB B σ := by
  induction e with
  | lit v => rfl
  | var x => rfl
  | get a i ih =>
      simp only [expression, Expr.evalB]
      rw [ih]
      simp only [environment, Equiv.symm_apply_apply]
  | bin op e f ihe ihf => simp [expression,Expr.evalB,ihe,ihf]

@[simp] theorem condition_evalB (names : Equiv.Perm String) (b : Cond) (B : ℕ) (σ : Env) :
    (condition names b).evalB B (environment names σ) = b.evalB B σ := by
  cases b <;> simp [condition,Cond.evalB]

/-- Every bounded operational derivation is transported constructor by
constructor, with the identical natural arithmetic and identical cost. -/
theorem bigStep (names : Equiv.Perm String) {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (h : BigStepB B c σ τ k) :
    BigStepB B (command names c) (environment names σ) (environment names τ) k := by
  induction h with
  | skip => exact .skip
  | assign h =>
      simpa [command] using BigStepB.assign
        (by simpa using h : (expression names _).evalB _ (environment names _) = _)
  | @store σ a i e k v hi he hk =>
      have hi' : (expression names i).evalB B (environment names σ) = some k := by
        simpa only [expression_evalB] using hi
      have he' : (expression names e).evalB B (environment names σ) = some v := by
        simpa only [expression_evalB] using he
      have hk' : k < ((environment names σ).arrs (names a)).length := by
        simpa only [environment, Equiv.symm_apply_apply] using hk
      simpa only [command, expression_size, environment_setArr] using
        (BigStepB.store (a := names a) hi' he' hk')
  | seq _ _ ih ih' => exact .seq ih ih'
  | @ite_true b c d σ τ k hb _ ih =>
      have hb' : (condition names b).evalB B (environment names σ) = some true :=
        (condition_evalB names b B σ).trans hb
      simpa only [command, condition_size] using
        (BigStepB.ite_true (d := command names d) hb' ih)
  | @ite_false b c d σ τ k hb _ ih =>
      have hb' : (condition names b).evalB B (environment names σ) = some false :=
        (condition_evalB names b B σ).trans hb
      simpa only [command, condition_size] using
        (BigStepB.ite_false (c := command names c) hb' ih)
  | while_true hb _ _ ih ih' =>
      simpa [command] using BigStepB.while_true (by simpa using hb) ih ih'
  | @while_false b c σ hb =>
      have hb' : (condition names b).evalB B (environment names σ) = some false :=
        (condition_evalB names b B σ).trans hb
      simpa only [command, condition_size] using
        (BigStepB.while_false (c := command names c) hb')
  | read h =>
      simpa [command,environment,Env.setVar] using
        (BigStepB.read (by simpa [environment] using h))
  | write h =>
      simpa [command,environment] using BigStepB.write
        (by simpa using h : (expression names _).evalB _ (environment names _) = _)

/-- Upper bounds transport unchanged as well. -/
theorem run (names : Equiv.Perm String) {B K : ℕ} {c : Com} {σ τ : Env}
    (h : Run B c σ τ K) :
    Run B (command names c) (environment names σ) (environment names τ) K := by
  obtain ⟨k,hk,hr⟩ := h
  exact ⟨k,hk,bigStep names hr⟩

/-- Reuse a complete source specification at a renamed array bank. -/
theorem spec (names : Equiv.Perm String) {B K : ℕ} {c : Com}
    {P : Env → Prop} {Q : Env → Env → Prop}
    (h : Spec B P c Q K) :
    Spec B (fun σ => P (environment names.symm σ)) (command names c)
      (fun σ τ => Q (environment names.symm σ) (environment names.symm τ)) K := by
  intro σ hσ
  obtain ⟨τ,hr,hQ⟩ := h (environment names.symm σ) hσ
  refine ⟨environment names τ,?_,?_⟩
  · simpa using run names hr
  · have hInverse : environment names.symm (environment names τ) = τ := by
      simpa only [Equiv.symm_symm] using environment_symm names.symm τ
    change Q (environment names.symm σ)
      (environment names.symm (environment names τ))
    rw [hInverse]
    exact hQ

/-- Exchange the source geometric bank with its separate candidate bank.
These three disjoint swaps are a genuine bijection of every array name. -/
def bank : Equiv.Perm String :=
  Equiv.swap "kuhn.base" "neighbor.base" *
    Equiv.swap "kuhn.perm" "neighbor.perm" *
      Equiv.swap "kuhn.inverse" "neighbor.inverse"

@[simp] theorem bank_base : bank "kuhn.base" = "neighbor.base" := by decide
@[simp] theorem bank_perm : bank "kuhn.perm" = "neighbor.perm" := by decide
@[simp] theorem bank_inverse : bank "kuhn.inverse" = "neighbor.inverse" := by decide
@[simp] theorem bank_neighborBase : bank "neighbor.base" = "kuhn.base" := by decide
@[simp] theorem bank_neighborPerm : bank "neighbor.perm" = "kuhn.perm" := by decide
@[simp] theorem bank_neighborInverse : bank "neighbor.inverse" = "kuhn.inverse" := by decide

/-- No source command or operational proof needs to be duplicated. -/
def candidate (c : Com) : Com := command bank c

theorem candidate_spec {B K : ℕ} {c : Com} {P : Env → Prop} {Q : Env → Env → Prop}
    (h : Spec B P c Q K) :
    Spec B (fun σ => P (environment bank.symm σ)) (candidate c)
      (fun σ τ => Q (environment bank.symm σ) (environment bank.symm τ)) K :=
  spec bank h

end FairDivision.FE.SpernerKuhnArrayBankRenameRAM
