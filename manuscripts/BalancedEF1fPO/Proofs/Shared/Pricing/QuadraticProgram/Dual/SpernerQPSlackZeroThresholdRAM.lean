import Lax109476Proofs.RamRational
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Exact zero-threshold comparison for degenerate FE query caps

A total FE query parser accepts `D=0` or `C=0`; the rational threshold
then equals zero. The positive-scale cross-product comparator is not
correct in this case. This fixed branch reads only the canonical
rational sign and numerator and marks the row tight exactly when the
slack is nonpositive.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSlackZeroThresholdRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

theorem fractionValue_le_zero_iff (s n d : ℕ) (hd : 0 < d) :
    fractionValue s n d ≤ 0 ↔ s = 1 ∨ n = 0 := by
  by_cases hs : s = 1
  · have hNonpos : fractionValue s n d ≤ 0 := by
      simp only [fractionValue, if_pos hs]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg d)
    exact iff_of_true hNonpos (Or.inl hs)
  · have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    simp only [hs, false_or]
    simp [fractionValue, hs, div_le_iff₀ hdq]

def compareZero : Com :=
  .ite (.eq (.var "rat.s") (.lit 1))
    (.assign "mask.bit" (.lit 1))
    (.ite (.eq (.var "rat.n") (.lit 0))
      (.assign "mask.bit" (.lit 1))
      (.assign "mask.bit" (.lit 0)))

theorem compareZero_spec (B : ℕ) (q : ℚ)
    (h1 : 1 < B) (hnum : q.num.natAbs < B) :
    Spec B (FractionOutput q) compareZero
      (fun _ τ => τ.vars "mask.bit" ≤ 1 ∧
        (τ.vars "mask.bit" = 1 ↔ q ≤ 0)) 10 := by
  intro σ hq
  have hsB : σ.vars "rat.s" < B := hq.2.2.2.trans_lt h1
  have hnB : σ.vars "rat.n" < B := by rw [hq.2.1]; exact hnum
  have heS : (Expr.var "rat.s").evalB B σ =
      some (σ.vars "rat.s") := evalB_var hsB
  have heN : (Expr.var "rat.n").evalB B σ =
      some (σ.vars "rat.n") := evalB_var hnB
  have he1 : (Expr.lit 1).evalB B σ = some 1 := evalB_lit h1
  have he0 : (Expr.lit 0).evalB B σ = some 0 := evalB_lit (by omega)
  have hdpos : 0 < σ.vars "rat.d" := by
    rw [hq.2.2.1]
    exact q.den_pos
  have hcriterion : q ≤ 0 ↔
      σ.vars "rat.s" = 1 ∨ σ.vars "rat.n" = 0 := by
    rw [← hq.1]
    exact fractionValue_le_zero_iff _ _ _ hdpos
  by_cases hs : σ.vars "rat.s" = 1
  · let τ := σ.setVar "mask.bit" 1
    have hc : (Cond.eq (.var "rat.s") (.lit 1)).evalB B σ =
        some true := by simpa [hs] using evalB_condEq heS he1
    have hr : Run B compareZero σ τ 10 := by
      have ha : Run B (.assign "mask.bit" (.lit 1)) σ τ 2 := by
        simpa only [τ, Expr.size] using Run.assign he1
      simpa only [compareZero] using (Run.ite_true hc ha).mono (by simp [Cond.size, Expr.size])
    refine ⟨τ, hr, ?_, ?_⟩
    · simp [τ, Env.setVar]
    · simp [τ, Env.setVar, hcriterion, hs]
  · have hcS : (Cond.eq (.var "rat.s") (.lit 1)).evalB B σ =
        some false := by simpa [hs] using evalB_condEq heS he1
    by_cases hn : σ.vars "rat.n" = 0
    · let τ := σ.setVar "mask.bit" 1
      have hcN : (Cond.eq (.var "rat.n") (.lit 0)).evalB B σ =
          some true := by simpa [hn] using evalB_condEq heN he0
      have ha : Run B (.assign "mask.bit" (.lit 1)) σ τ 2 := by
        simpa only [τ, Expr.size] using Run.assign he1
      have hr : Run B compareZero σ τ 10 := by
        simpa only [compareZero] using
          (Run.ite_false hcS (Run.ite_true hcN ha)).mono (by simp [Cond.size, Expr.size])
      refine ⟨τ, hr, ?_, ?_⟩
      · simp [τ, Env.setVar]
      · simp [τ, Env.setVar, hcriterion, hs, hn]
    · let τ := σ.setVar "mask.bit" 0
      have hcN : (Cond.eq (.var "rat.n") (.lit 0)).evalB B σ =
          some false := by simpa [hn] using evalB_condEq heN he0
      have ha : Run B (.assign "mask.bit" (.lit 0)) σ τ 2 := by
        simpa only [τ, Expr.size] using Run.assign he0
      have hr : Run B compareZero σ τ 10 := by
        simpa only [compareZero] using
          (Run.ite_false hcS (Run.ite_false hcN ha)).mono (by simp [Cond.size, Expr.size])
      refine ⟨τ, hr, ?_, ?_⟩
      · simp [τ, Env.setVar]
      · simp [τ, Env.setVar, hcriterion, hs, hn]

end FairDivision.FE.SpernerQPSlackZeroThresholdRAM
