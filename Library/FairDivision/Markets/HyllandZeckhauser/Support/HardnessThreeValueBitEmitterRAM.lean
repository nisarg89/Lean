import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketWordSize

/-!
# One costed market-cell writer

The market construction computes a tag `0`, `1`, or `2` for each buyer-good
pair. This fixed IMP+ program branches on the tag and emits the literal
Boolean code of `0`, `1/2`, or `1`. The proof accounts for both tests and
all output writes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThreeValueBitEmitterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

/-- The exact Boolean entry code selected by a three-valued tag. -/
def entryBits (tag : ℕ) : List Bool :=
  if tag = 0 then FairDivision.FE.rationalEntryBits 0
  else if tag = 1 then FairDivision.FE.rationalEntryBits (1 / 2)
  else FairDivision.FE.rationalEntryBits 1

/-- Fixed branch program used once per cell of the valuation table. -/
def emitEntry : Com :=
  .ite (.eq (.var "entry.tag") (.lit 0)) emitZeroEntry
    (.ite (.eq (.var "entry.tag") (.lit 1)) emitHalfEntry emitOneEntry)

/-- The writer appends the exact public rational code and uses a fixed
number of machine steps per output bit. -/
theorem emitEntry_run (B : ℕ) (hB : 2 < B)
    (tag : ℕ) (htag : tag ≤ 2) (σ : Env)
    (hσ : σ.vars "entry.tag" = tag) :
    ∃ τ, Run B emitEntry σ τ
        (9 + 2 * threeValueEntryBitBudget) ∧
      τ.out = σ.out ++ bitWords (entryBits tag) := by
  have htagB : tag < B := by omega
  have hvar : (Expr.var "entry.tag").evalB B σ = some tag := by
    have hval : σ.vars "entry.tag" < B := by simpa [hσ] using htagB
    simpa only [hσ] using
      (evalB_var (B := B) (σ := σ) (x := "entry.tag") hval)
  have hzero : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  have hone : (Expr.lit 1).evalB B σ = some 1 :=
    evalB_lit (by omega)
  by_cases hz : tag = 0
  · obtain ⟨τ, hr, hout⟩ := emitZeroEntry_run B (by omega) σ
    refine ⟨τ, ?_, ?_⟩
    · have hlen : (FairDivision.FE.rationalEntryBits 0).length ≤
          threeValueEntryBitBudget := by
        change FairDivision.FE.rationalEntryBitCost (0 : ℚ) ≤ _
        exact threeValueEntryBitCost_le 0 (Or.inl rfl)
      have htest :
          (Cond.eq (.var "entry.tag") (.lit 0)).evalB B σ =
            some true := by
        simpa only [Bool.beq_eq_decide_eq, hz, decide_true] using
          (evalB_condEq hvar hzero)
      apply (Run.ite_true htest hr).mono
      simp only [Cond.size, Expr.size] at *
      omega
    · simpa only [entryBits, if_pos hz] using hout
  · have hfirst :
        (Cond.eq (.var "entry.tag") (.lit 0)).evalB B σ =
          some false := by
      simpa only [Bool.beq_eq_decide_eq, hz, decide_false] using
        (evalB_condEq hvar hzero)
    by_cases ho : tag = 1
    · obtain ⟨τ, hr, hout⟩ := emitHalfEntry_run B (by omega) σ
      have hsecond :
          (Cond.eq (.var "entry.tag") (.lit 1)).evalB B σ =
            some true := by
        simpa only [Bool.beq_eq_decide_eq, ho, decide_true] using
          (evalB_condEq hvar hone)
      refine ⟨τ, ?_, ?_⟩
      · have hlen :
            (FairDivision.FE.rationalEntryBits (1 / 2)).length ≤
              threeValueEntryBitBudget := by
          change FairDivision.FE.rationalEntryBitCost (1 / 2 : ℚ) ≤ _
          exact threeValueEntryBitCost_le (1 / 2) (Or.inr (Or.inl rfl))
        apply (Run.ite_false hfirst (Run.ite_true hsecond hr)).mono
        simp only [Cond.size, Expr.size] at *
        omega
      · simpa only [entryBits, if_neg hz, if_pos ho] using hout
    · obtain ⟨τ, hr, hout⟩ := emitOneEntry_run B (by omega) σ
      have hsecond :
          (Cond.eq (.var "entry.tag") (.lit 1)).evalB B σ =
            some false := by
        simpa only [Bool.beq_eq_decide_eq, ho, decide_false] using
          (evalB_condEq hvar hone)
      refine ⟨τ, ?_, ?_⟩
      · have hlen : (FairDivision.FE.rationalEntryBits 1).length ≤
            threeValueEntryBitBudget := by
          change FairDivision.FE.rationalEntryBitCost (1 : ℚ) ≤ _
          exact threeValueEntryBitCost_le 1 (Or.inr (Or.inr rfl))
        apply (Run.ite_false hfirst (Run.ite_false hsecond hr)).mono
        simp only [Cond.size, Expr.size] at *
        omega
      · simpa only [entryBits, if_neg hz, if_neg ho] using hout

end ThreeValueBitEmitterRAM
end FairDivision.FE.Hardness
