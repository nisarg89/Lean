import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Bounded evaluation of fixed arithmetic IMP+ expressions

The FE market's local population formulas have no array access.  A
single structural lemma checks every intermediate word of such an
expression by comparing the maximum of its subtree values with the
RAM bound.  The same lemma is available to the other FE arithmetic
selectors.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace BoundedPureExpr

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- This syntactic class contains literals, registers, and binary
arithmetic, but no array lookup. -/
def Expr.IsPure : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .get _ _ => False
  | .bin _ e f => Expr.IsPure e ∧ Expr.IsPure f

/-- Total natural-number value for a pure expression. The unused array
case is assigned zero so the function is total. -/
def Expr.pureValue : Expr → Env → ℕ
  | .lit n, _ => n
  | .var x, σ => σ.vars x
  | .get _ _, _ => 0
  | .bin op e f, σ =>
      op.apply (Expr.pureValue e σ) (Expr.pureValue f σ)

/-- Largest value of any subtree, including the whole expression. -/
def Expr.pureMax : Expr → Env → ℕ
  | .lit n, _ => n
  | .var x, σ => σ.vars x
  | .get _ _, _ => 0
  | .bin op e f, σ =>
      max (max (Expr.pureMax e σ) (Expr.pureMax f σ))
        (op.apply (Expr.pureValue e σ) (Expr.pureValue f σ))

theorem Expr.eval_eq_pureValue
    (e : Expr) (σ : Env) (hp : Expr.IsPure e) :
    e.eval σ = some (Expr.pureValue e σ) := by
  induction e with
  | lit n => rfl
  | var x => rfl
  | get a i => exact False.elim hp
  | bin op e f ihe ihf =>
      rcases hp with ⟨he, hf⟩
      simp [Expr.eval, Expr.pureValue,
        ihe he, ihf hf]

/-- A bound on every subtree value proves bounded-word evaluation in
one induction. -/
theorem Expr.evalB_of_pureMax_lt
    (e : Expr) (σ : Env) (B : ℕ)
    (hp : Expr.IsPure e) (hmax : Expr.pureMax e σ < B) :
    e.evalB B σ = some (Expr.pureValue e σ) := by
  induction e with
  | lit n =>
      simpa [Expr.pureValue, Expr.pureMax] using
        (evalB_lit (B := B) (σ := σ)
          (by simpa [Expr.pureMax] using hmax))
  | var x =>
      simpa [Expr.pureValue, Expr.pureMax] using
        (evalB_var (B := B) (σ := σ)
          (x := x) (by simpa [Expr.pureMax] using hmax))
  | get a i => exact False.elim hp
  | bin op e f ihe ihf =>
      rcases hp with ⟨he, hf⟩
      have heB : Expr.pureMax e σ < B := by
        have hle : Expr.pureMax e σ ≤
            Expr.pureMax (.bin op e f) σ := by
          exact (le_max_left (Expr.pureMax e σ) (Expr.pureMax f σ)).trans (le_max_left _ _)
        exact hle.trans_lt hmax
      have hfB : Expr.pureMax f σ < B := by
        have hle : Expr.pureMax f σ ≤
            Expr.pureMax (.bin op e f) σ := by
          exact (le_max_right (Expr.pureMax e σ) (Expr.pureMax f σ)).trans (le_max_left _ _)
        exact hle.trans_lt hmax
      have hvalB :
          op.apply (Expr.pureValue e σ) (Expr.pureValue f σ) < B := by
        have hle :
            op.apply (Expr.pureValue e σ) (Expr.pureValue f σ) ≤
              Expr.pureMax (.bin op e f) σ := by
          exact le_max_right _ _
        exact hle.trans_lt hmax
      simpa [Expr.pureValue] using
        (evalB_bin (op:=op) (ihe he heB)
          (ihf hf hfB) hvalB)

end BoundedPureExpr
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.BoundedPureExpr

open Lax808846Proofs.Imp

/-- The root value is one of the values included in `pureMax`. -/
theorem Expr.pureValue_le_pureMax
    (e : Expr) (σ : Env) :
    Expr.pureValue e σ ≤ Expr.pureMax e σ := by
  cases e with
  | lit n => exact le_refl _
  | var x => exact le_refl _
  | get a i => exact le_refl _
  | bin op e f =>
      exact le_max_right _ _

end FairDivision.FE.Hardness.BoundedPureExpr
