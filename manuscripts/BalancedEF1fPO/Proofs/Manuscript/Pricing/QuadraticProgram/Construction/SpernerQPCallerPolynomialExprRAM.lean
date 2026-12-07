import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Fixed natural-polynomial expression compiler for FE numeric fields

The FE header contains several large but fixed natural polynomials.
This small AST translates them to IMP+ expressions and proves exact
bounded evaluation once every arithmetic node fits the chosen word.
The node guard is an explicit mathematical obligation; downstream FE
leaves discharge it from the selected word cap.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPCallerPolynomialExprRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

inductive NatExpr where
  | lit : ℕ → NatExpr
  | reg : String → NatExpr
  | add : NatExpr → NatExpr → NatExpr
  | mul : NatExpr → NatExpr → NatExpr
  deriving Repr

namespace NatExpr

def value (σ : Env) : NatExpr → ℕ
  | .lit n => n
  | .reg x => σ.vars x
  | .add e f => e.value σ + f.value σ
  | .mul e f => e.value σ * f.value σ

def code : NatExpr → Expr
  | .lit n => .lit n
  | .reg x => .var x
  | .add e f => .add e.code f.code
  | .mul e f => .mul e.code f.code

/-- `Fits` states every intermediate natural word guard, not just the
final value bound. It is the exact precondition of bounded IMP+ `evalB`. -/
def Fits (B : ℕ) (σ : Env) : NatExpr → Prop
  | .lit n => n < B
  | .reg x => σ.vars x < B
  | .add e f => Fits B σ e ∧ Fits B σ f ∧
      e.value σ + f.value σ < B
  | .mul e f => Fits B σ e ∧ Fits B σ f ∧
      e.value σ * f.value σ < B

theorem evalB_of_fits (B : ℕ) (σ : Env) (e : NatExpr)
    (h : e.Fits B σ) :
    e.code.evalB B σ = some (e.value σ) := by
  induction e with
  | lit n => simpa [code, value, Fits] using
      (evalB_lit (B := B) (σ := σ) h)
  | reg x => simpa [code, value, Fits] using
      (evalB_var (B := B) (σ := σ) h)
  | add a b iha ihb =>
      rcases h with ⟨ha, hb, hab⟩
      simpa [code, value, Bop.apply_add] using
        (evalB_bin (op := .add) (iha ha) (ihb hb)
          (by simpa [Bop.apply_add, value] using hab))
  | mul a b iha ihb =>
      rcases h with ⟨ha, hb, hab⟩
      simpa [code, value, Bop.apply_mul] using
        (evalB_bin (op := .mul) (iha ha) (ihb hb)
          (by simpa [Bop.apply_mul, value] using hab))

/-- A fixed AST always gives fixed source syntax and source cost. -/
def assign (dst : String) (e : NatExpr) : Com :=
  .assign dst e.code

theorem assign_spec (B : ℕ) (dst : String) (e : NatExpr) :
    Spec B (fun σ => e.Fits B σ) (assign dst e)
      (fun σ τ => τ.vars dst = e.value σ ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (1 + e.code.size) := by
  intro σ h
  have hr := Run.assign (x := dst) (evalB_of_fits B σ e h)
  exact ⟨σ.setVar dst (e.value σ),
    by simpa [assign] using hr,
    by simp [Env.setVar], rfl, rfl, rfl⟩

end NatExpr

end FairDivision.FE.SpernerQPCallerPolynomialExprRAM
