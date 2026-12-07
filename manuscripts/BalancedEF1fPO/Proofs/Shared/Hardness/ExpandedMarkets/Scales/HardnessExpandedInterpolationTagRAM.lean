import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationNumericTag
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed RAM branch for one intermediate-row value category

The manuscript's two interpolation stages require only three tests on
natural words: the stage, the source value tag, and the first-stage
endpoint. This program assigns the exact zero/middle/one category of
one intermediate expanded-market cell.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedInterpolationTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Compute the category for an intermediate agent and an original
good from the source cell tag. -/
def computeTag : Com :=
  .ite (.lt (.var "copy.t") (.var "copy.T"))
    (.ite (.eq (.var "copy.srcTag") (.lit 2))
      (.ite (.eq (.add (.var "copy.t") (.lit 1))
          (.var "copy.T"))
        (.assign "copy.tag" (.lit 2))
        (.assign "copy.tag" (.lit 1)))
      (.assign "copy.tag" (.lit 0)))
    (.ite (.eq (.var "copy.srcTag") (.lit 2))
      (.assign "copy.tag" (.lit 2))
      (.ite (.eq (.var "copy.srcTag") (.lit 1))
        (.assign "copy.tag" (.lit 1))
        (.assign "copy.tag" (.lit 0))))

theorem computeTag_spec
    (B T t sourceTag : ℕ)
    (hTB : T < B) (htB : t + 1 < B)
    (hsourceB : sourceTag < B) (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.t" = t ∧
        σ.vars "copy.srcTag" = sourceTag)
      computeTag
      (fun σ τ =>
        τ.vars "copy.tag" =
          (if t < T then
            if sourceTag = 2 then
              (if t + 1 = T then 2 else 1)
            else 0
          else if sourceTag = 2 then 2
          else if sourceTag = 1 then 1
          else 0) ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      20 := by
  intro σ ⟨hTreg, htreg, hsourceReg⟩
  have htEval : (Expr.var "copy.t").evalB B σ = some t := by
    simpa only [htreg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.t")
        (by simpa only [htreg] using (by omega : t < B)))
  have hTEval : (Expr.var "copy.T").evalB B σ = some T := by
    simpa only [hTreg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.T")
        (by simpa only [hTreg] using hTB))
  have hsourceEval : (Expr.var "copy.srcTag").evalB B σ =
      some sourceTag := by
    simpa only [hsourceReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.srcTag")
        (by simpa only [hsourceReg] using hsourceB))
  have hphaseTest :
      (Cond.lt (.var "copy.t") (.var "copy.T")).evalB B σ =
        some (decide (t < T)) :=
    evalB_condLt htEval hTEval
  have htwoTest :
      (Cond.eq (.var "copy.srcTag") (.lit 2)).evalB B σ =
        some (sourceTag == 2) :=
    evalB_condEq hsourceEval (evalB_lit hthreeB)
  have honeTest :
      (Cond.eq (.var "copy.srcTag") (.lit 1)).evalB B σ =
        some (sourceTag == 1) :=
    evalB_condEq hsourceEval
      (evalB_lit (by omega : 1 < B))
  have hnextEval :
      (Expr.add (.var "copy.t") (.lit 1)).evalB B σ =
        some (t + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) htEval
        (evalB_lit (by omega : 1 < B)) htB)
  have hendTest :
      (Cond.eq (.add (.var "copy.t") (.lit 1))
        (.var "copy.T")).evalB B σ =
          some (t + 1 == T) :=
    evalB_condEq hnextEval hTEval
  by_cases hphase : t < T
  · have hphaseTrue :
        (Cond.lt (.var "copy.t") (.var "copy.T")).evalB B σ =
          some true := by simpa [hphase] using hphaseTest
    by_cases htwo : sourceTag = 2
    · have htwoTrue :
          (Cond.eq (.var "copy.srcTag") (.lit 2)).evalB B σ =
            some true := by simpa [htwo] using htwoTest
      by_cases hend : t + 1 = T
      · let τ := σ.setVar "copy.tag" 2
        have hendTrue :
            (Cond.eq (.add (.var "copy.t") (.lit 1))
              (.var "copy.T")).evalB B σ =
                some true := by simpa [hend] using hendTest
        have hassign : Run B (.assign "copy.tag" (.lit 2))
            σ τ 2 := by
          simpa [τ, Expr.size] using
            Run.assign (evalB_lit hthreeB)
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [computeTag] using
            (Run.ite_true hphaseTrue
              (Run.ite_true htwoTrue
                (Run.ite_true hendTrue hassign))).mono
                  (by decide)
        · simp [τ, hphase, htwo, hend]
      · let τ := σ.setVar "copy.tag" 1
        have hendFalse :
            (Cond.eq (.add (.var "copy.t") (.lit 1))
              (.var "copy.T")).evalB B σ =
                some false := by simpa [hend] using hendTest
        have hassign : Run B (.assign "copy.tag" (.lit 1))
            σ τ 2 := by
          simpa [τ, Expr.size] using
            Run.assign (evalB_lit (by omega : 1 < B))
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [computeTag] using
            (Run.ite_true hphaseTrue
              (Run.ite_true htwoTrue
                (Run.ite_false hendFalse hassign))).mono
                  (by decide)
        · simp [τ, hphase, htwo, hend]
    · let τ := σ.setVar "copy.tag" 0
      have htwoFalse :
          (Cond.eq (.var "copy.srcTag") (.lit 2)).evalB B σ =
            some false := by simpa [htwo] using htwoTest
      have hassign : Run B (.assign "copy.tag" (.lit 0))
          σ τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign (evalB_lit (by omega : 0 < B))
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeTag] using
          (Run.ite_true hphaseTrue
            (Run.ite_false htwoFalse hassign)).mono
              (by decide)
      · simp [τ, hphase, htwo]
  · have hphaseFalse :
        (Cond.lt (.var "copy.t") (.var "copy.T")).evalB B σ =
          some false := by simpa [hphase] using hphaseTest
    by_cases htwo : sourceTag = 2
    · let τ := σ.setVar "copy.tag" 2
      have htwoTrue :
          (Cond.eq (.var "copy.srcTag") (.lit 2)).evalB B σ =
            some true := by simpa [htwo] using htwoTest
      have hassign : Run B (.assign "copy.tag" (.lit 2))
          σ τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign (evalB_lit hthreeB)
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeTag] using
          (Run.ite_false hphaseFalse
            (Run.ite_true htwoTrue hassign)).mono
              (by decide)
      · simp [τ, hphase, htwo]
    · have htwoFalse :
          (Cond.eq (.var "copy.srcTag") (.lit 2)).evalB B σ =
            some false := by simpa [htwo] using htwoTest
      by_cases hone : sourceTag = 1
      · let τ := σ.setVar "copy.tag" 1
        have honeTrue :
            (Cond.eq (.var "copy.srcTag") (.lit 1)).evalB B σ =
              some true := by simpa [hone] using honeTest
        have hassign : Run B (.assign "copy.tag" (.lit 1))
            σ τ 2 := by
          simpa [τ, Expr.size] using
            Run.assign (evalB_lit (by omega : 1 < B))
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [computeTag] using
            (Run.ite_false hphaseFalse
              (Run.ite_false htwoFalse
                (Run.ite_true honeTrue hassign))).mono
                  (by decide)
        · simp [τ, hphase, htwo, hone]
      · let τ := σ.setVar "copy.tag" 0
        have honeFalse :
            (Cond.eq (.var "copy.srcTag") (.lit 1)).evalB B σ =
              some false := by simpa [hone] using honeTest
        have hassign : Run B (.assign "copy.tag" (.lit 0))
            σ τ 2 := by
          simpa [τ, Expr.size] using
            Run.assign (evalB_lit (by omega : 0 < B))
        refine ⟨τ, ?_, ?_, rfl, rfl⟩
        · simpa [computeTag] using
            (Run.ite_false hphaseFalse
              (Run.ite_false htwoFalse
                (Run.ite_false honeFalse hassign))).mono
                  (by decide)
        · simp [τ, hphase, htwo, hone]

/-- Specialized endpoint: the bounded RAM branch computes the same
integer-only tag as the finite interpolation formula. -/
theorem computeTag_fin_spec
    (B T : ℕ) (t : Fin (2 * T - 1))
    (sourceTag : ℕ)
    (hTB : T < B) (htB : t.val + 1 < B)
    (hsourceB : sourceTag < B) (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.t" = t.val ∧
        σ.vars "copy.srcTag" = sourceTag)
      computeTag
      (fun σ τ =>
        τ.vars "copy.tag" =
          expandedInterpolationNumericCategory T t sourceTag ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      20 := by
  intro σ hσ
  obtain ⟨τ, hr, htag, harr, hout⟩ :=
    computeTag_spec B T t.val sourceTag
      hTB htB hsourceB hthreeB σ hσ
  refine ⟨τ, hr, ?_, harr, hout⟩
  by_cases hp : t.val < T
  · simpa [expandedInterpolationNumericCategory, expandedInterpolationNumericLevelTag, hp] using htag
  · have hend : t.val + 1 ≠ T := by omega
    simpa [expandedInterpolationNumericCategory, expandedInterpolationNumericLevelTag, hp, hend] using htag

end ExpandedInterpolationTagRAM
end FairDivision.FE.Hardness
