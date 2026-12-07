import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdOperandLeavesRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdInteriorNumbers
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed operand selector for a unary threshold cell

The kind selector has already distinguished constant cells from
interior AND/OR cells. The remaining fixed tree writes zero operands
for constants and calls the matching arithmetic leaf for an interior
cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdOperandsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdNumericFields
open StrongSpernerUnaryThresholdInteriorNumbers
open StrongSpernerUnaryThresholdOperandLeavesRAM

def chooseThresholdCellOperands : Com :=
  .ite (.lt (.var "source.kind") (.lit 4))
    putZeroOperands
    (.ite (.lt (.var "unary.slot") (.lit 1))
      putThresholdAndOperands
      putThresholdOrOperands)

theorem chooseThresholdCellOperands_spec
    (B M k r slot : ℕ)
    (hB : 5 < B)
    (hk : k < B) (hr : r < B)
    (hslot : slot < B)
    (hprev : thresholdPreviousRowBase M k < B)
    (hcurrent : thresholdCurrentRowBase M k < B)
    (htwice : 2 * r < B)
    (hprevSum :
      thresholdPreviousRowBase M k + 2 * r < B)
    (handFirst :
      thresholdPreviousRowBase M k +
        2 * r - 1 < B)
    (horFirst :
      thresholdPreviousRowBase M k +
        2 * r + 1 < B)
    (horSecond :
      thresholdCurrentRowBase M k +
        2 * r < B) :
    Spec B
      (fun σ =>
        σ.vars "source.kind" =
          (thresholdCellTriple M k r slot).1 ∧
        σ.vars "unary.slot" = slot ∧
        σ.vars "unary.row" = k ∧
        σ.vars "unary.prevRowBase" =
          thresholdPreviousRowBase M k ∧
        σ.vars "unary.rowBase" =
          thresholdCurrentRowBase M k ∧
        σ.vars "unary.twiceThreshold" =
          2 * r)
      chooseThresholdCellOperands
      (fun σ τ =>
        τ.vars "source.arg0" =
          (thresholdCellTriple M k r slot).2.1 ∧
        τ.vars "source.arg1" =
          (thresholdCellTriple M k r slot).2.2 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  intro σ ⟨hkindσ, hslotσ, hrowσ,
    hprevσ, hcurrentσ, htwiceσ⟩
  let T := thresholdCellTriple M k r slot
  have hkindB : T.1 < B := by
    unfold T thresholdCellTriple
    split_ifs <;> omega
  have eKind : (Expr.var "source.kind").evalB B σ =
      some T.1 := by
    simpa [T, hkindσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.kind")
        (by simpa [T, hkindσ] using hkindB))
  have e4 : (Expr.lit 4).evalB B σ =
      some 4 := evalB_lit (by omega)
  have eKindCond :
      (Cond.lt (.var "source.kind") (.lit 4)).evalB B σ =
        some (decide (T.1 < 4)) := by
    exact evalB_condLt eKind e4
  by_cases hconst : k = 0 ∨ r = 0 ∨ k < r
  · have htriple := thresholdCellTriple_constant
      M k r slot hconst
    have hkindSmall : T.1 < 4 := by
      rcases hconst with hk0 | hr0 | hlarge
      · simp [T, thresholdCellTriple, hk0]
        split_ifs <;> omega
      · by_cases hk0 : k = 0
        · simp [T, thresholdCellTriple, hk0]
          split_ifs <;> omega
        · simp [T, thresholdCellTriple, hk0,
            hr0]
      · by_cases hk0 : k = 0
        · simp [T, thresholdCellTriple, hk0]
          split_ifs <;> omega
        · have hr0 : r ≠ 0 := by omega
          simp [T, thresholdCellTriple,
            hk0, hr0, hlarge]
    obtain ⟨τ, hrZero, ha0,
      ha1, harr, hin, hout⟩ :=
      putZeroOperands_run B (by omega) σ
    have hr : Run B chooseThresholdCellOperands
        σ τ 30 := by
      exact (Run.ite_true
        (by simpa [hkindSmall] using eKindCond)
        hrZero).mono
          (by simp [chooseThresholdCellOperands,
            Cond.size, Expr.size])
    exact ⟨τ, hr,
      by simpa only [T, htriple, Prod.fst, Prod.snd] using ha0,
      by simpa only [T, htriple, Prod.fst, Prod.snd] using ha1,
      harr, hin, hout⟩
  · have hkpos : 0 < k := by omega
    have hrpos : 0 < r := by omega
    have hinside : r ≤ k := by omega
    have hkindLarge : ¬ T.1 < 4 := by
      by_cases hs0 : slot = 0
      · dsimp only [T]
        rw [hs0, thresholdCellTriple_and M k r hkpos hrpos hinside]
        norm_num
      · dsimp only [T]
        rw [thresholdCellTriple_or M k r slot hkpos hrpos hinside hs0]
        norm_num
    have eSlot : (Expr.var "unary.slot").evalB B σ =
        some slot := by
      simpa [hslotσ] using
        (evalB_var (B := B) (σ := σ)
          (x := "unary.slot")
          (by simpa [hslotσ] using hslot))
    have eSlotCond :
        (Cond.lt (.var "unary.slot") (.lit 1)).evalB B σ =
          some (decide (slot < 1)) := by
      exact evalB_condLt eSlot
        (evalB_lit (by omega))
    by_cases hs0 : slot = 0
    · have htriple := thresholdCellTriple_and
        M k r hkpos hrpos hinside
      obtain ⟨τ, hrAnd, ha0,
        ha1, harr, hin, hout⟩ :=
        (putThresholdAndOperands_spec B
          (thresholdPreviousRowBase M k)
          (2 * r) k (by omega)
          hprev htwice hk hprevSum
          handFirst (by omega))
          σ ⟨hprevσ, htwiceσ, hrowσ⟩
      have hinner : Run B
          (.ite (.lt (.var "unary.slot") (.lit 1))
            putThresholdAndOperands
            putThresholdOrOperands)
          σ τ 20 := by
        exact (Run.ite_true
          (by simpa [hs0] using eSlotCond)
          hrAnd).mono
            (by simp [Cond.size, Expr.size])
      have hr : Run B chooseThresholdCellOperands
          σ τ 30 := by
        exact (Run.ite_false
          (by simpa [hkindLarge]
            using eKindCond)
          hinner).mono
            (by simp [chooseThresholdCellOperands,
              Cond.size, Expr.size])
      exact ⟨τ, hr,
        by simpa only [T, hs0, htriple, Prod.fst, Prod.snd]
          using ha0,
        by simpa only [T, hs0, htriple, Prod.fst, Prod.snd]
          using ha1,
        harr, hin, hout⟩
    · have htriple := thresholdCellTriple_or
        M k r slot hkpos hrpos hinside hs0
      obtain ⟨τ, hrOr, ha0,
        ha1, harr, hin, hout⟩ :=
        (putThresholdOrOperands_spec B
          (thresholdPreviousRowBase M k)
          (thresholdCurrentRowBase M k)
          (2 * r) (by omega)
          hprev hcurrent htwice
          hprevSum horFirst horSecond)
          σ ⟨hprevσ, hcurrentσ,
            htwiceσ⟩
      have hinner : Run B
          (.ite (.lt (.var "unary.slot") (.lit 1))
            putThresholdAndOperands
            putThresholdOrOperands)
          σ τ 20 := by
        exact (Run.ite_false
          (by simpa [hs0] using eSlotCond)
          hrOr).mono
            (by simp [Cond.size, Expr.size])
      have hr : Run B chooseThresholdCellOperands
          σ τ 30 := by
        exact (Run.ite_false
          (by simpa [hkindLarge]
            using eKindCond)
          hinner).mono
            (by simp [chooseThresholdCellOperands,
              Cond.size, Expr.size])
      exact ⟨τ, hr,
        by simpa only [T, htriple, Prod.fst, Prod.snd]
          using ha0,
        by simpa only [T, htriple, Prod.fst, Prod.snd]
          using ha1,
        harr, hin, hout⟩

end StrongSpernerUnaryThresholdOperandsRAM
end FairDivision.FE.Hardness
