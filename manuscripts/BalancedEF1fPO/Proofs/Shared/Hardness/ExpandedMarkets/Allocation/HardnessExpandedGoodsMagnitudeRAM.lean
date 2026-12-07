import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedTagArithmetic
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed RAM arithmetic for one expanded copied-goods entry

The source table producer supplies a three-way category and the current
row's grid index. This fixed program computes the exact positive integer
numerator of the copied goods value. The table traversal and array stores
are separate modules.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedGoodsMagnitudeRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Zero, one, and middle categories have the paper's three explicit
integer goods levels. -/
def computeMagnitude : Com :=
  .ite (.eq (.var "copy.tag") (.lit 0))
    (.assign "rat.n" (.mul (.lit 2) (.var "copy.T")))
    (.ite (.eq (.var "copy.tag") (.lit 2))
      (.assign "rat.n" (.mul (.lit 4) (.var "copy.T")))
      (.assign "rat.n"
        (.add (.mul (.lit 2) (.var "copy.T"))
          (.var "copy.r"))))

/-- All arithmetic and branch tests use words below the RAM cap. -/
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
        τ.vars "rat.n" = expandedGoodsTagMagnitude T tag r ∧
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
  have hmid : 2 * T + r < B := by omega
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
  have hmulTwo :
      (Expr.mul (.lit 2) (.var "copy.T")).evalB B σ =
        some (2 * T) := by
    simpa only [hTreg, Bop.apply_mul] using
      (evalB_bin (op := .mul) (evalB_lit htwoB) hTEval
        (by simpa only [Bop.apply_mul] using htwoT))
  by_cases hzero : tag = 0
  · let τ := σ.setVar "rat.n" (2 * T)
    have htest :
        (Cond.eq (.var "copy.tag") (.lit 0)).evalB B σ =
          some true := by simpa [hzero] using hzeroTest
    have hassign : Run B
        (.assign "rat.n" (.mul (.lit 2) (.var "copy.T")))
        σ τ 4 := by
      simpa [τ, Expr.size] using Run.assign hmulTwo
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeMagnitude] using
        (Run.ite_true htest hassign).mono (by decide)
    · simp [τ, expandedGoodsTagMagnitude, hzero]
  · have htest :
        (Cond.eq (.var "copy.tag") (.lit 0)).evalB B σ =
          some false := by simpa [hzero] using hzeroTest
    have htwoTest :
        (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
          some (tag == 2) :=
      evalB_condEq htagEval (evalB_lit htwoB)
    by_cases hone : tag = 2
    · let τ := σ.setVar "rat.n" (4 * T)
      have htestTwo :
          (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
            some true := by simpa [hone] using htwoTest
      have hmulFour :
          (Expr.mul (.lit 4) (.var "copy.T")).evalB B σ =
            some (4 * T) := by
        simpa only [hTreg, Bop.apply_mul] using
          (evalB_bin (op := .mul) (evalB_lit hfourB) hTEval
            (by simpa only [Bop.apply_mul] using hfourT))
      have hassign : Run B
          (.assign "rat.n" (.mul (.lit 4) (.var "copy.T")))
          σ τ 4 := by
        simpa [τ, Expr.size] using Run.assign hmulFour
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeMagnitude] using
          (Run.ite_false htest
            (Run.ite_true htestTwo hassign)).mono (by decide)
      · simp [τ, expandedGoodsTagMagnitude, hzero, hone]
    · let τ := σ.setVar "rat.n" (2 * T + r)
      have htestTwo :
          (Cond.eq (.var "copy.tag") (.lit 2)).evalB B σ =
            some false := by simpa [hone] using htwoTest
      have hrEval : (Expr.var "copy.r").evalB B σ = some r := by
        simpa only [hrReg] using
          (evalB_var (B := B) (σ := σ) (x := "copy.r")
            (by simpa only [hrReg] using hrB))
      have hsum :
          (Expr.add (.mul (.lit 2) (.var "copy.T"))
            (.var "copy.r")).evalB B σ =
              some (2 * T + r) := by
        simpa only [Bop.apply_add] using
          (evalB_bin (op := .add) hmulTwo hrEval
            (by simpa only [Bop.apply_add] using hmid))
      have hassign : Run B
          (.assign "rat.n"
            (.add (.mul (.lit 2) (.var "copy.T"))
              (.var "copy.r"))) σ τ 6 := by
        simpa [τ, Expr.size] using Run.assign hsum
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeMagnitude] using
          (Run.ite_false htest
            (Run.ite_false htestTwo hassign)).mono (by decide)
      · simp [τ, expandedGoodsTagMagnitude, hzero, hone]

end ExpandedGoodsMagnitudeRAM
end FairDivision.FE.Hardness
