import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationCoordinatesRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedIntermediateRowIndexRAM
import Mathlib.Tactic

/-!
# Fixed physical common-grid row-index program

The row index is `T` for an original agent, zero for a reference agent,
and a two-stage interpolation numerator for an intermediate agent. This
fixed branch is the second shared array producer for the copied goods
and chores public words.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedRowIndexRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Compute one physical row's common-grid numerator. -/
def computeRowIndex : Com :=
  .ite (.lt (.var "copy.row")
      (.var "copy.originals"))
    (.assign "copy.r" (.var "copy.T"))
    (.ite (.lt (.var "copy.row")
        (.var "copy.twice"))
      (.assign "copy.r" (.lit 0))
      (.seq ExpandedInterpolationCoordinatesRAM.decodeCoordinates
        ExpandedIntermediateRowIndexRAM.computeRowIndex))

theorem computeRowIndex_spec
    (B n k T row good : ℕ) (hT : 0 < T)
    (hrowB : row < B) (hgoodB : good < B)
    (hnB : n < B) (hkB : k < B) (hTB : T < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hfourTB : 4 * T + 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.row" = row ∧
        σ.vars "copy.good" = good ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.interpLen" = 2 * T - 1)
      computeRowIndex
      (fun σ τ =>
        τ.vars "copy.r" =
          expandedNumericRowIndex n k T hT row ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      40 := by
  intro σ ⟨hnreg, hkreg, hTreg, hrowReg,
    hgoodReg, horiginalsReg, htwiceReg,
    hinterpLenReg⟩
  have hrowEval : (Expr.var "copy.row").evalB B σ =
      some row := by
    simpa only [hrowReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.row")
        (by simpa only [hrowReg] using hrowB))
  have horiginalsEval :
      (Expr.var "copy.originals").evalB B σ =
        some (n * k) := by
    simpa only [horiginalsReg] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.originals")
        (by simpa only [horiginalsReg] using horiginalsB))
  have htwiceEval :
      (Expr.var "copy.twice").evalB B σ =
        some (2 * (n * k)) := by
    simpa only [htwiceReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.twice")
        (by simpa only [htwiceReg] using htwiceB))
  have horiginalsTest :
      (Cond.lt (.var "copy.row")
        (.var "copy.originals")).evalB B σ =
          some (decide (row < n * k)) :=
    evalB_condLt hrowEval horiginalsEval
  have htwiceTest :
      (Cond.lt (.var "copy.row")
        (.var "copy.twice")).evalB B σ =
          some (decide (row < 2 * (n * k))) :=
    evalB_condLt hrowEval htwiceEval
  by_cases horiginal : row < n * k
  · have horiginalTrue :
        (Cond.lt (.var "copy.row")
          (.var "copy.originals")).evalB B σ =
            some true := by
      simpa [horiginal] using horiginalsTest
    have hTEval : (Expr.var "copy.T").evalB B σ =
        some T := by
      simpa only [hTreg] using
        (evalB_var (B := B) (σ := σ) (x := "copy.T")
          (by simpa only [hTreg] using hTB))
    let τ := σ.setVar "copy.r" T
    have hassign : Run B
        (.assign "copy.r" (.var "copy.T"))
        σ τ 2 := by
      simpa [τ, Expr.size] using Run.assign hTEval
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeRowIndex] using
        (Run.ite_true horiginalTrue hassign).mono
          (by norm_num [Cond.size, Expr.size] <;> omega)
    · simp [τ, expandedNumericRowIndex, horiginal]
  · have horiginalFalse :
        (Cond.lt (.var "copy.row")
          (.var "copy.originals")).evalB B σ =
            some false := by
      simpa [horiginal] using horiginalsTest
    by_cases hreference : row < 2 * (n * k)
    · have hreferenceTrue :
          (Cond.lt (.var "copy.row")
            (.var "copy.twice")).evalB B σ =
              some true := by
        simpa [hreference] using htwiceTest
      let τ := σ.setVar "copy.r" 0
      have hassign : Run B
          (.assign "copy.r" (.lit 0))
          σ τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign (evalB_lit (by omega : 0 < B))
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeRowIndex] using
          (Run.ite_false horiginalFalse
            (Run.ite_true hreferenceTrue hassign)).mono
              (by norm_num [Cond.size, Expr.size] <;> omega)
      · simp [τ, expandedNumericRowIndex,
          horiginal, hreference]
    · have hreferenceFalse :
          (Cond.lt (.var "copy.row")
            (.var "copy.twice")).evalB B σ =
              some false := by
        simpa [hreference] using htwiceTest
      let off := row - 2 * (n * k)
      let rem := off % (2 * T - 1)
      have hlenPos := interpolationBlockLength_pos T hT
      have hremLt : rem < 2 * T - 1 :=
        Nat.mod_lt _ hlenPos
      have hremNextB : rem + 1 < B := by omega
      have hremTwiceB : 2 * (rem + 1) < B := by
        omega
      have hthreeB : 2 < B := by omega
      obtain ⟨υ, hrCoords, hoffReg, hsrcRow,
        htreg, hsrcGood, harrCoords, houtCoords⟩ :=
        (ExpandedInterpolationCoordinatesRAM.decodeCoordinates_spec
          B row good (2 * (n * k))
            (2 * T - 1) k
          hrowB hgoodB htwiceB hinterpLenB hkB)
          σ ⟨hrowReg, hgoodReg, htwiceReg,
            hinterpLenReg, hkreg⟩
      have hυT : υ.vars "copy.T" = T := by
        rw [hrCoords.frame_var "copy.T" (by decide)]
        exact hTreg
      obtain ⟨τ, hrIntermediate, hrvalue,
        harrIntermediate, houtIntermediate⟩ :=
        (ExpandedIntermediateRowIndexRAM.computeRowIndex_spec
          B T rem hTB hremNextB hremTwiceB hthreeB)
          υ ⟨hυT, htreg⟩
      refine ⟨τ, ?_, ?_, ?_, ?_⟩
      · simpa [computeRowIndex] using
          (Run.ite_false horiginalFalse
            (Run.ite_false hreferenceFalse
              (hrCoords.seq hrIntermediate))).mono
                (by norm_num [Cond.size, Expr.size] <;> omega)
      · by_cases small : (row - 2*(n*k)) % (2*T-1) < T <;> simpa [expandedNumericRowIndex, small,
          numericInterpolationIndex,
          horiginal, hreference, off, rem]
          using hrvalue
      · exact harrIntermediate.trans harrCoords
      · exact houtIntermediate.trans houtCoords

end ExpandedRowIndexRAM
end FairDivision.FE.Hardness
