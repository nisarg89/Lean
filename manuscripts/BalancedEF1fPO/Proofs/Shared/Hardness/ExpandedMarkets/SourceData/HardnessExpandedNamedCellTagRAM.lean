import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedOriginalCellTagRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedInterpolationCellTagRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedNumericCategoryLists
import Mathlib.Tactic

/-!
# One complete FE expanded-market category cell

This is the fixed physical branch over all named agent and good
populations. Original cells read a source tag, reference cells have
zero tag, intermediate cells apply the manuscript's interpolation
rule, universal goods have one tag, and zero goods have zero tag.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedNamedCellTagRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The fixed one-cell category producer, after the physical copy
index has been divided by `Q`. -/
def computeCellTag : Com :=
  .ite (.lt (.var "copy.good")
      (.var "copy.originals"))
    (.ite (.lt (.var "copy.row")
        (.var "copy.originals"))
      ExpandedOriginalCellTagRAM.computeCellTag
      (.ite (.lt (.var "copy.row")
          (.var "copy.twice"))
        (.assign "copy.tag" (.lit 0))
        ExpandedInterpolationCellTagRAM.computeCellTag))
    (.ite (.lt (.var "copy.good")
        (.var "copy.goodLimit"))
      (.assign "copy.tag" (.lit 2))
      (.assign "copy.tag" (.lit 0)))

/-- Pointwise correctness and cost for every named expanded-market
cell. All numeric headers are fixed registers, not Lean parameters of
the command text. -/
theorem computeCellTag_named_spec
    {n k T d : ℕ} (hT : 0 < T) (hk : 0 < k)
    (sourceTag : Fin n → Fin n → ℕ)
    (htag : ∀ i h, sourceTag i h ≤ 2)
    (a : ExpandedAgent n k T)
    (g : ExpandedGood n k T d)
    (B : ℕ)
    (hAB : expandedAgentCount n k T < B)
    (hnB : n < B) (hkB : k < B)
    (hTB : T < B) (hcountB : n * n < B)
    (horiginalsB : n * k < B)
    (htwiceB : 2 * (n * k) < B)
    (hgoodLimitB :
      n * k + universalGoodCount n k d < B)
    (hinterpLenB : 2 * T - 1 < B)
    (hthreeB : 2 < B) :
    Spec B
      (fun σ =>
        σ.arrs "source.tags" =
          sourceTagArrayWords sourceTag ∧
        σ.vars "copy.n" = n ∧
        σ.vars "copy.k" = k ∧
        σ.vars "copy.T" = T ∧
        σ.vars "copy.row" =
          ((expandedAgentCode n k T) a).val ∧
        σ.vars "copy.good" =
          ((expandedGoodCode n k T d) g).val ∧
        σ.vars "copy.originals" = n * k ∧
        σ.vars "copy.twice" = 2 * (n * k) ∧
        σ.vars "copy.goodLimit" =
          n * k + universalGoodCount n k d ∧
        σ.vars "copy.interpLen" = 2 * T - 1)
      computeCellTag
      (fun σ τ =>
        τ.vars "copy.tag" =
          expandedNamedNumericCategory sourceTag a g ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      64 := by
  intro σ ⟨hsourceArray, hnreg, hkreg, hTreg,
    hrowReg, hgoodReg, horiginalsReg,
    htwiceReg, hgoodLimitReg, hlenReg⟩
  let row := ((expandedAgentCode n k T) a).val
  let good := ((expandedGoodCode n k T d) g).val
  have hrowB : row < B :=
    (expandedAgentCode n k T a).isLt.trans hAB
  have hgoodB : good < B :=
    (expandedGoodCode n k T d g).isLt.trans hAB
  have hgoodEval : (Expr.var "copy.good").evalB B σ =
      some good := by
    simpa only [good, hgoodReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.good")
        (by simpa only [good, hgoodReg] using hgoodB))
  have hrowEval : (Expr.var "copy.row").evalB B σ =
      some row := by
    simpa only [row, hrowReg] using
      (evalB_var (B := B) (σ := σ) (x := "copy.row")
        (by simpa only [row, hrowReg] using hrowB))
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
      (evalB_var (B := B) (σ := σ)
        (x := "copy.twice")
        (by simpa only [htwiceReg] using htwiceB))
  have hlimitEval :
      (Expr.var "copy.goodLimit").evalB B σ =
        some (n * k + universalGoodCount n k d) := by
    simpa only [hgoodLimitReg] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.goodLimit")
        (by simpa only [hgoodLimitReg] using hgoodLimitB))
  have hgoodTest :
      (Cond.lt (.var "copy.good")
        (.var "copy.originals")).evalB B σ =
          some (decide (good < n * k)) :=
    evalB_condLt hgoodEval horiginalsEval
  have hrowTest :
      (Cond.lt (.var "copy.row")
        (.var "copy.originals")).evalB B σ =
          some (decide (row < n * k)) :=
    evalB_condLt hrowEval horiginalsEval
  have htwiceTest :
      (Cond.lt (.var "copy.row")
        (.var "copy.twice")).evalB B σ =
          some (decide (row < 2 * (n * k))) :=
    evalB_condLt hrowEval htwiceEval
  have hlimitTest :
      (Cond.lt (.var "copy.good")
        (.var "copy.goodLimit")).evalB B σ =
          some (decide
            (good < n * k + universalGoodCount n k d)) :=
    evalB_condLt hgoodEval hlimitEval
  rcases g with (g | g)
  · rcases g with (g | g)
    · rcases g with ⟨h, gc⟩
      have hgoodVal := expandedGoodCode_original_val
        (T := T) (d := d) h gc
      have hgoodOriginal : good < n * k := by
        simpa [good, hgoodVal] using
          copiedBlockIndex_lt h gc
      have hgoodTrue :
          (Cond.lt (.var "copy.good")
            (.var "copy.originals")).evalB B σ =
              some true := by
        simpa [hgoodOriginal] using hgoodTest
      rcases a with (a | a)
      · rcases a with (a | a)
        · rcases a with ⟨i, ac⟩
          have hrowVal := expandedAgentCode_original_val
            (T := T) i ac
          have hrowOriginal : row < n * k := by
            simpa [row, hrowVal] using
              copiedBlockIndex_lt i ac
          have hrowTrue :
              (Cond.lt (.var "copy.row")
                (.var "copy.originals")).evalB B σ =
                  some true := by
            simpa [hrowOriginal] using hrowTest
          obtain ⟨τ, hr, htagCell, harr, hout⟩ :=
            (ExpandedOriginalCellTagRAM.computeCellTag_spec
              hk sourceTag htag i h ac gc B
              (by simpa [row, hrowVal] using hrowB)
              (by simpa [good, hgoodVal] using hgoodB)
              hnB hkB hcountB hthreeB)
              σ ⟨hsourceArray, hnreg,
                by simpa [row, hrowVal] using hrowReg,
                by simpa [good, hgoodVal] using hgoodReg,
                hkreg⟩
          refine ⟨τ, ?_, ?_, harr, hout⟩
          · simpa [computeCellTag] using
              (Run.ite_true hgoodTrue
                (Run.ite_true hrowTrue hr)).mono
                  (by norm_num [Cond.size, Expr.size] <;> omega)
          · simpa [expandedNamedNumericCategory]
              using htagCell
        · rcases a with ⟨i, ac⟩
          have hrowVal := expandedAgentCode_reference_val
            (T := T) i ac
          have hsmall : k * i.val + ac.val < n * k :=
            copiedBlockIndex_lt i ac
          have hrowOriginal : ¬ row < n * k := by
            dsimp [row]
            rw [hrowVal]
            omega
          have hrowReference : row < 2 * (n * k) := by
            dsimp [row]
            rw [hrowVal]
            omega
          have hrowFalse :
              (Cond.lt (.var "copy.row")
                (.var "copy.originals")).evalB B σ =
                  some false := by
            simpa [hrowOriginal] using hrowTest
          have htwiceTrue :
              (Cond.lt (.var "copy.row")
                (.var "copy.twice")).evalB B σ =
                  some true := by
            simpa [hrowReference] using htwiceTest
          let τ := σ.setVar "copy.tag" 0
          have hr : Run B
              (.assign "copy.tag" (.lit 0))
              σ τ 2 := by
            simpa [τ, Expr.size] using
              Run.assign (evalB_lit (by omega : 0 < B))
          refine ⟨τ, ?_, ?_, rfl, rfl⟩
          · simpa [computeCellTag] using
              (Run.ite_true hgoodTrue
                (Run.ite_false hrowFalse
                  (Run.ite_true htwiceTrue hr))).mono
                    (by norm_num [Cond.size, Expr.size] <;> omega)
          · simp [τ, expandedNamedNumericCategory]
      · rcases a with ⟨i, t⟩
        have hrowVal := expandedAgentCode_interpolation_val
          (k := k) i t
        have hrowOriginal : ¬ row < n * k := by
          dsimp [row]
          rw [hrowVal, Nat.mul_assoc]
          omega
        have hrowReference : ¬ row < 2 * (n * k) := by
          dsimp [row]
          rw [hrowVal, Nat.mul_assoc]
          omega
        have hrowFalse :
            (Cond.lt (.var "copy.row")
              (.var "copy.originals")).evalB B σ =
                some false := by
          simpa [hrowOriginal] using hrowTest
        have htwiceFalse :
            (Cond.lt (.var "copy.row")
              (.var "copy.twice")).evalB B σ =
                some false := by
          simpa [hrowReference] using htwiceTest
        obtain ⟨τ, hr, htagCell, harr, hout⟩ :=
          (ExpandedInterpolationCellTagRAM.computeCellTag_spec
            hT hk sourceTag htag i h t gc B
            (by simpa [row, hrowVal] using hrowB)
            (by simpa [good, hgoodVal] using hgoodB)
            htwiceB hinterpLenB hkB hnB
            hcountB hTB hthreeB)
            σ ⟨hsourceArray, hnreg, hTreg,
              by simpa [row, hrowVal] using hrowReg,
              by simpa [good, hgoodVal] using hgoodReg,
              htwiceReg, hlenReg, hkreg⟩
        refine ⟨τ, ?_, ?_, harr, hout⟩
        · simpa [computeCellTag] using
            (Run.ite_true hgoodTrue
              (Run.ite_false hrowFalse
                (Run.ite_false htwiceFalse hr))).mono
                  (by norm_num [Cond.size, Expr.size] <;> omega)
        · simpa [expandedNamedNumericCategory]
            using htagCell
    · have hgoodVal := expandedGoodCode_universal_val
        (T := T) g
      have hgoodOriginal : ¬ good < n * k := by
        dsimp [good]
        rw [hgoodVal]
        omega
      have hgoodUniversal :
          good < n * k + universalGoodCount n k d := by
        dsimp [good]
        rw [hgoodVal]
        omega
      have hgoodFalse :
          (Cond.lt (.var "copy.good")
            (.var "copy.originals")).evalB B σ =
              some false := by
        simpa [hgoodOriginal] using hgoodTest
      have hlimitTrue :
          (Cond.lt (.var "copy.good")
            (.var "copy.goodLimit")).evalB B σ =
              some true := by
        simpa [hgoodUniversal] using hlimitTest
      let τ := σ.setVar "copy.tag" 2
      have hr : Run B
          (.assign "copy.tag" (.lit 2))
          σ τ 2 := by
        simpa [τ, Expr.size] using
          Run.assign (evalB_lit hthreeB)
      refine ⟨τ, ?_, ?_, rfl, rfl⟩
      · simpa [computeCellTag] using
          (Run.ite_false hgoodFalse
            (Run.ite_true hlimitTrue hr)).mono
              (by norm_num [Cond.size, Expr.size] <;> omega)
      · simp [τ, expandedNamedNumericCategory]
  · have hgoodVal := expandedGoodCode_zero_val g
    have hgoodOriginal : ¬ good < n * k := by
      dsimp [good]
      rw [hgoodVal]
      omega
    have hgoodUniversal :
        ¬ good < n * k + universalGoodCount n k d := by
      dsimp [good]
      rw [hgoodVal]
      omega
    have hgoodFalse :
        (Cond.lt (.var "copy.good")
          (.var "copy.originals")).evalB B σ =
            some false := by
      simpa [hgoodOriginal] using hgoodTest
    have hlimitFalse :
        (Cond.lt (.var "copy.good")
          (.var "copy.goodLimit")).evalB B σ =
            some false := by
      simpa [hgoodUniversal] using hlimitTest
    let τ := σ.setVar "copy.tag" 0
    have hr : Run B
        (.assign "copy.tag" (.lit 0)) σ τ 2 := by
      simpa [τ, Expr.size] using
        Run.assign (evalB_lit (by omega : 0 < B))
    refine ⟨τ, ?_, ?_, rfl, rfl⟩
    · simpa [computeCellTag] using
        (Run.ite_false hgoodFalse
          (Run.ite_false hlimitFalse hr)).mono
            (by norm_num [Cond.size, Expr.size] <;> omega)
    · simp [τ, expandedNamedNumericCategory]

end ExpandedNamedCellTagRAM
end FairDivision.FE.Hardness
