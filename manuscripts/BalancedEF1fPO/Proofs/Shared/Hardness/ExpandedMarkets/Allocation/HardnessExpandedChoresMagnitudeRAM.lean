import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedTagArithmetic
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed RAM arithmetic for one expanded copied-chores entry

The negative utility has canonical sign one and the magnitude computed
here. Because the row index is at most `2T`, the middle subtraction is
nonnegative and lies within the same fixed alphabet as the other cases.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedChoresMagnitudeRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The manuscript's three possible positive chore-cost magnitudes. -/
def computeMagnitude : Com :=
  .ite (.eq (.var "copy.tag") (.lit 0))
    (.assign "rat.n" (.mul (.lit 4) (.var "copy.T")))
    (.ite (.eq (.var "copy.tag") (.lit 2))
      (.assign "rat.n" (.mul (.lit 2) (.var "copy.T")))
      (.assign "rat.n"
        (.sub (.mul (.lit 4) (.var "copy.T"))
          (.var "copy.r"))))

theorem computeMagnitude_spec
    (B T tag r : ℕ)
    (hcap : 8 * T + 3 < B) (hTpos : 0 < T)
    (htag : tag ≤ 2) (hr : r ≤ 2 * T) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.tag" = tag ∧
        σ.vars "copy.r" = r)
      computeMagnitude
      (fun σ τ =>
        τ.vars "rat.n" = expandedChoresTagMagnitude T tag r ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      14 := by
  intro σ ⟨hTreg, htagReg, hrReg⟩
  have htagB : tag < B := by omega
  have hTB : T < B := by omega
  have hrB : r < B := by omega
  have htwoB : 2 < B := by omega
  have hfourB : 4 < B := by omega
  have htwoT : 2 * T < B := by omega
  have hfourT : 4 * T < B := by omega
  have hmiddle : 4 * T - r < B := by omega
  have hTEval : (Expr.var "copy.T").evalB B σ = some T := by
    simpa only [hTreg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.T")
        (by simpa only [hTreg] using hTB))
  have htagEval : (Expr.var "copy.tag").evalB B σ =
      some tag := by
    simpa only [htagReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.tag")
        (by simpa only [htagReg] using htagB))
  have hzeroTest :
      (Cond.eq (.var "copy.tag") (.lit 0)).evalB B σ =
        some (tag == 0) :=
    evalB_condEq htagEval (evalB_lit (by omega : 0 < B))
  have hmulFour :
      (Expr.mul (.lit 4) (.var "copy.T")).evalB B σ =
        some (4 * T) := by
    simpa only [hTreg, Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit hfourB) hTEval
        (by simpa only [Bop.apply_mul] using hfourT))
  by_cases hzero : tag = 0
  · let τ := σ.setVar "rat.n" (4 * T)
    have htest :
        (Cond.eq (.var "copy.tag") (.lit 0)).evalB B σ =
          some true := by simpa [hzero] using hzeroTest
    have hassign : Run B
        (.assign "rat.n" (.mul (.lit 4) (.var "copy.T")))
        σ τ 4 := by
      simpa [τ, Expr.size] using Run.assign hmulFour
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeMagnitude] using
        (Run.ite_true htest hassign).mono (by decide)
    · simp [τ, expandedChoresTagMagnitude, hzero]
  · have htest :
        (Cond.eq (.var "copy.tag") (.lit 0)).evalB B σ =
          some false := by simpa [hzero] using hzeroTest
    have htwoTest :
        (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
          some (tag == 2) :=
      evalB_condEq htagEval (evalB_lit htwoB)
    by_cases hone : tag = 2
    · let τ := σ.setVar "rat.n" (2 * T)
      have htestTwo :
          (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
            some true := by simpa [hone] using htwoTest
      have hmulTwo :
          (Expr.mul (.lit 2) (.var "copy.T")).evalB B σ =
            some (2 * T) := by
        simpa only [hTreg, Bop.apply_mul] using
          (evalB_bin (op := .mul) (evalB_lit htwoB) hTEval
            (by simpa only [Bop.apply_mul] using htwoT))
      have hassign : Run B
          (.assign "rat.n" (.mul (.lit 2) (.var "copy.T")))
          σ τ 4 := by
        simpa [τ, Expr.size] using Run.assign hmulTwo
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeMagnitude] using
          (Run.ite_false htest
            (Run.ite_true htestTwo hassign)).mono (by decide)
      · simp [τ, expandedChoresTagMagnitude, hzero, hone]
    · let τ := σ.setVar "rat.n" (4 * T - r)
      have htestTwo :
          (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
            some false := by simpa [hone] using htwoTest
      have hrEval : (Expr.var "copy.r").evalB B σ = some r := by
        simpa only [hrReg] using
          (evalB_var (B := B) (σ := σ) (x := "copy.r")
            (by simpa only [hrReg] using hrB))
      have hdiff :
          (Expr.sub (.mul (.lit 4) (.var "copy.T"))
            (.var "copy.r")).evalB B σ =
              some (4 * T - r) := by
        simpa only [Bop.apply_sub] using
          (evalB_bin (op := .sub) hmulFour hrEval
            (by simpa only [Bop.apply_sub] using hmiddle))
      have hassign : Run B
          (.assign "rat.n"
            (.sub (.mul (.lit 4) (.var "copy.T"))
              (.var "copy.r"))) σ τ 6 := by
        simpa [τ, Expr.size] using Run.assign hdiff
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeMagnitude] using
          (Run.ite_false htest
            (Run.ite_false htestTwo hassign)).mono (by decide)
      · simp [τ, expandedChoresTagMagnitude, hzero, hone]

end ExpandedChoresMagnitudeRAM
end FairDivision.FE.Hardness
