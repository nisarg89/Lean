import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagArray
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Finite tag of one decoded source rational

The canonical rational arrays already contain sign, numerator magnitude,
and denominator. One fixed comparison tree recognizes zero and one;
the remaining source value has the middle tag. This classification
needs no rational arithmetic inside the physical RAM.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceRationalTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- Category of a represented canonical rational triple. -/
def representedSourceCategory
    (sign numerator denominator : ℕ) : ℕ :=
  if numerator = 0 then 0
  else if sign = 0 then
    if numerator = denominator then 2 else 1
  else 1

/-- The represented triple has the public source category on the
three promised source values. -/
theorem representedSourceCategory_correct
    (q : ℚ) (hq : q = 0 ∨ q = 1 / 2 ∨ q = 1) :
    representedSourceCategory
      (rationalSign q) q.num.natAbs q.den =
      expandedEntryCategory q := by
  rcases hq with hq | hq | hq
  · subst q
    norm_num [representedSourceCategory,
      expandedEntryCategory, rationalSign]
  · subst q
    norm_num [representedSourceCategory,
      expandedEntryCategory, rationalSign]
  · subst q
    norm_num [representedSourceCategory,
      expandedEntryCategory, rationalSign]

/-- Compare the three loaded fields and write one two-bit category. -/
def classifyLoaded : Com :=
  .ite (.eq (.var "left.n") (.lit 0))
    (.assign "copy.tag" (.lit 0))
    (.ite (.eq (.var "left.s") (.lit 0))
      (.ite (.eq (.var "left.n") (.var "left.d"))
        (.assign "copy.tag" (.lit 2))
        (.assign "copy.tag" (.lit 1)))
      (.assign "copy.tag" (.lit 1)))

/-- The finite comparison tree reads the canonical rational triple and
preserves all arrays and output. -/
theorem classifyLoaded_spec
    (B sign numerator denominator : ℕ)
    (hsignB : sign < B) (hnumB : numerator < B)
    (hdenB : denominator < B) (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "left.s" = sign ∧
        σ.vars "left.n" = numerator ∧
        σ.vars "left.d" = denominator)
      classifyLoaded
      (fun σ τ =>
        τ.vars "copy.tag" =
          representedSourceCategory sign numerator denominator ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      18 := by
  intro σ ⟨hsign, hnum, hden⟩
  have hnumEval : (Expr.var "left.n").evalB B σ =
      some numerator := by
    simpa only [hnum] using
      (evalB_var (B := B) (σ := σ) (x := "left.n")
        (by simpa only [hnum] using hnumB))
  have hsignEval : (Expr.var "left.s").evalB B σ =
      some sign := by
    simpa only [hsign] using
      (evalB_var (B := B) (σ := σ) (x := "left.s")
        (by simpa only [hsign] using hsignB))
  have hdenEval : (Expr.var "left.d").evalB B σ =
      some denominator := by
    simpa only [hden] using
      (evalB_var (B := B) (σ := σ) (x := "left.d")
        (by simpa only [hden] using hdenB))
  have hzeroTest :
      (Cond.eq (.var "left.n") (.lit 0)).evalB B σ =
        some (numerator == 0) :=
    evalB_condEq hnumEval (evalB_lit (by omega : 0 < B))
  have hsignTest :
      (Cond.eq (.var "left.s") (.lit 0)).evalB B σ =
        some (sign == 0) :=
    evalB_condEq hsignEval (evalB_lit (by omega : 0 < B))
  have honeTest :
      (Cond.eq (.var "left.n") (.var "left.d")).evalB B σ =
        some (numerator == denominator) :=
    evalB_condEq hnumEval hdenEval
  by_cases hzero : numerator = 0
  · let τ := σ.setVar "copy.tag" 0
    have htest :
        (Cond.eq (.var "left.n") (.lit 0)).evalB B σ =
          some true := by simpa [hzero] using hzeroTest
    have hassign : Run B
        (.assign "copy.tag" (.lit 0)) σ τ 2 := by
      simpa [τ, Expr.size] using
        (Run.assign (evalB_lit (by omega : 0 < B)))
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [classifyLoaded] using
        (Run.ite_true htest hassign).mono (by decide)
    · simp [τ, representedSourceCategory, hzero]
  · have htest :
        (Cond.eq (.var "left.n") (.lit 0)).evalB B σ =
          some false := by simpa [hzero] using hzeroTest
    by_cases hpositive : sign = 0
    · have hsignTrue :
          (Cond.eq (.var "left.s") (.lit 0)).evalB B σ =
            some true := by simpa [hpositive] using hsignTest
      by_cases hone : numerator = denominator
      · let τ := σ.setVar "copy.tag" 2
        have honeTrue :
            (Cond.eq (.var "left.n") (.var "left.d")).evalB B σ =
              some true := by simpa [hone] using honeTest
        have hassign : Run B
            (.assign "copy.tag" (.lit 2)) σ τ 2 := by
          simpa [τ, Expr.size] using
            (Run.assign (evalB_lit hthreeB))
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [classifyLoaded] using
            (Run.ite_false htest
              (Run.ite_true hsignTrue
                (Run.ite_true honeTrue hassign))).mono
                  (by decide)
        · simp [τ, representedSourceCategory,
            hzero, hpositive, hone] <;> omega
      · let τ := σ.setVar "copy.tag" 1
        have honeFalse :
            (Cond.eq (.var "left.n") (.var "left.d")).evalB B σ =
              some false := by simpa [hone] using honeTest
        have hassign : Run B
            (.assign "copy.tag" (.lit 1)) σ τ 2 := by
          simpa [τ, Expr.size] using
            (Run.assign (evalB_lit (by omega : 1 < B)))
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [classifyLoaded] using
            (Run.ite_false htest
              (Run.ite_true hsignTrue
                (Run.ite_false honeFalse hassign))).mono
                  (by decide)
        · simp [τ, representedSourceCategory,
            hzero, hpositive, hone] <;> omega
    · let τ := σ.setVar "copy.tag" 1
      have hsignFalse :
          (Cond.eq (.var "left.s") (.lit 0)).evalB B σ =
            some false := by simpa [hpositive] using hsignTest
      have hassign : Run B
          (.assign "copy.tag" (.lit 1)) σ τ 2 := by
        simpa [τ, Expr.size] using
          (Run.assign (evalB_lit (by omega : 1 < B)))
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [classifyLoaded] using
          (Run.ite_false htest
            (Run.ite_false hsignFalse hassign)).mono
              (by decide)
      · simp [τ, representedSourceCategory,
          hzero, hpositive]

end ExpandedSourceRationalTagRAM
end FairDivision.FE.Hardness
