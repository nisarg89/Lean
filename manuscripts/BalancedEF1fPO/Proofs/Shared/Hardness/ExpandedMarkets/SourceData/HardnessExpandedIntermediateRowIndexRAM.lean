import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericRowIndex
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed RAM common-grid index for one intermediate row

The first interpolation stage uses numerator `2(t+1)` on the common
`2T` grid. The second uses `t+1-T`. A fixed branch writes that integer
from the already decoded intermediate index.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedIntermediateRowIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Compute the common-grid middle numerator of one intermediate row. -/
def computeRowIndex : Com :=
  .ite (.lt (.var "copy.t") (.var "copy.T"))
    (.assign "copy.r"
      (.mul (.lit 2)
        (.add (.var "copy.t") (.lit 1))))
    (.assign "copy.r"
      (.sub (.add (.var "copy.t") (.lit 1))
        (.var "copy.T")))

theorem computeRowIndex_spec
    (B T t : ℕ)
    (hTB : T < B) (htNextB : t + 1 < B)
    (htwiceB : 2 * (t + 1) < B)
    (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.t" = t)
      computeRowIndex
      (fun σ τ =>
        τ.vars "copy.r" =
          (if t < T then 2 * (t + 1)
          else t + 1 - T) ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      10 := by
  intro σ ⟨hTreg, htreg⟩
  have htEval : (Expr.var "copy.t").evalB B σ =
      some t := by
    simpa only [htreg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.t")
        (by simpa only [htreg] using
          (by omega : t < B)))
  have hTEval : (Expr.var "copy.T").evalB B σ =
      some T := by
    simpa only [hTreg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.T")
        (by simpa only [hTreg] using hTB))
  have hphaseTest :
      (Cond.lt (.var "copy.t")
        (.var "copy.T")).evalB B σ =
          some (decide (t < T)) :=
    evalB_condLt htEval hTEval
  have hnextEval :
      (Expr.add (.var "copy.t") (.lit 1)).evalB B σ =
        some (t + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) htEval
        (evalB_lit (by omega : 1 < B)) htNextB)
  by_cases hphase : t < T
  · have hphaseTrue :
        (Cond.lt (.var "copy.t")
          (.var "copy.T")).evalB B σ =
            some true := by
      simpa [hphase] using hphaseTest
    have hmulEval :
        (Expr.mul (.lit 2)
          (.add (.var "copy.t") (.lit 1))).evalB B σ =
            some (2 * (t + 1)) := by
      simpa only [Bop.apply_mul] using
        (evalB_bin (op := .mul) (evalB_lit hthreeB)
          hnextEval htwiceB)
    let τ := σ.setVar "copy.r" (2 * (t + 1))
    have hassign : Run B
        (.assign "copy.r"
          (.mul (.lit 2)
            (.add (.var "copy.t") (.lit 1))))
        σ τ 6 := by
      simpa [τ, Expr.size] using Run.assign hmulEval
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeRowIndex] using
        (Run.ite_true hphaseTrue hassign).mono
          (by norm_num [Cond.size, Expr.size] <;> omega)
    · simp [τ, hphase]
  · have hphaseFalse :
        (Cond.lt (.var "copy.t")
          (.var "copy.T")).evalB B σ =
            some false := by
      simpa [hphase] using hphaseTest
    have hsubB : t + 1 - T < B := by omega
    have hsubEval :
        (Expr.sub
          (.add (.var "copy.t") (.lit 1))
          (.var "copy.T")).evalB B σ =
            some (t + 1 - T) := by
      simpa only [Bop.apply_sub] using
        (evalB_bin (op := .sub) hnextEval hTEval hsubB)
    let τ := σ.setVar "copy.r" (t + 1 - T)
    have hassign : Run B
        (.assign "copy.r"
          (.sub
            (.add (.var "copy.t") (.lit 1))
            (.var "copy.T")))
        σ τ 6 := by
      simpa [τ, Expr.size] using Run.assign hsubEval
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeRowIndex] using
        (Run.ite_false hphaseFalse hassign).mono
          (by norm_num [Cond.size, Expr.size] <;> omega)
    · simp [τ, hphase]

/-- Finite row endpoint matching the numerical copied-market formula. -/
theorem computeRowIndex_fin_spec
    (B T : ℕ) (t : Fin (2 * T - 1))
    (hTB : T < B) (htNextB : t.val + 1 < B)
    (htwiceB : 2 * (t.val + 1) < B)
    (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.T" = T ∧
        σ.vars "copy.t" = t.val)
      computeRowIndex
      (fun σ τ =>
        τ.vars "copy.r" =
          (if t.val < T then 2 * (t.val + 1)
          else t.val + 1 - T) ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      10 :=
  computeRowIndex_spec B T t.val
    hTB htNextB htwiceB hthreeB

end ExpandedIntermediateRowIndexRAM
end FairDivision.FE.Hardness
