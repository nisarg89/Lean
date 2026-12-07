import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdKindRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed operand leaves for unary-threshold cells

Constant cells use two canonical zero operands. Interior AND and OR
cells use the previous row base, current row base, doubled threshold,
and row cursor. All arithmetic is performed by fixed RAM assignments.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdOperandLeavesRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- The canonical unused-operand pair. -/
def putZeroOperands : Com :=
  .seq (.assign "source.arg0" (.lit 0))
    (.assign "source.arg1" (.lit 0))

theorem putZeroOperands_run
    (B : ℕ) (hB : 0 < B) (σ : Env) :
    ∃ τ, Run B putZeroOperands σ τ 4 ∧
      τ.vars "source.arg0" = 0 ∧
      τ.vars "source.arg1" = 0 ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let υ := σ.setVar "source.arg0" 0
  let τ := υ.setVar "source.arg1" 0
  have r0 : Run B
      (.assign "source.arg0" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit hB)
  have r1 : Run B
      (.assign "source.arg1" (.lit 0))
      υ τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign (evalB_lit hB)
  exact ⟨τ,
    by simpa [putZeroOperands] using
      r0.seq r1,
    by simp [τ, υ], by simp [τ],
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

/-- `prevBase + 2r - 1` is the previous row's `r-1` threshold
output; `k-1` is the current input bit. -/
def putThresholdAndOperands : Com :=
  .seq
    (.assign "source.arg0"
      (.sub
        (.add (.var "unary.prevRowBase")
          (.var "unary.twiceThreshold"))
        (.lit 1)))
    (.assign "source.arg1"
      (.sub (.var "unary.row") (.lit 1)))

/-- `prevBase + 2r + 1` is the previous row's `r` threshold output;
`rowBase + 2r` is the current cell's preceding AND slot. -/
def putThresholdOrOperands : Com :=
  .seq
    (.assign "source.arg0"
      (.add
        (.add (.var "unary.prevRowBase")
          (.var "unary.twiceThreshold"))
        (.lit 1)))
    (.assign "source.arg1"
      (.add (.var "unary.rowBase")
        (.var "unary.twiceThreshold")))

private theorem evalCellVar
    (B : ℕ) (σ : Env)
    (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

theorem putThresholdAndOperands_spec
    (B prev twice row : ℕ)
    (hB : 1 < B)
    (hprev : prev < B)
    (htwice : twice < B)
    (hrow : row < B)
    (hsum : prev + twice < B)
    (hfirst : prev + twice - 1 < B)
    (hsecond : row - 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.prevRowBase" = prev ∧
        σ.vars "unary.twiceThreshold" = twice ∧
        σ.vars "unary.row" = row)
      putThresholdAndOperands
      (fun σ τ =>
        τ.vars "source.arg0" =
          prev + twice - 1 ∧
        τ.vars "source.arg1" = row - 1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      10 := by
  intro σ ⟨hprevσ, htwiceσ, hrowσ⟩
  have eprev := evalCellVar B σ
    "unary.prevRowBase" prev hprev hprevσ
  have etwice := evalCellVar B σ
    "unary.twiceThreshold" twice
    htwice htwiceσ
  have esum :
      (Expr.add (.var "unary.prevRowBase")
        (.var "unary.twiceThreshold")).evalB B σ =
          some (prev + twice) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eprev etwice
        (by simpa only [hprevσ,
          htwiceσ, Bop.apply_add] using hsum))
  have efirst :
      (Expr.sub
        (.add (.var "unary.prevRowBase")
          (.var "unary.twiceThreshold"))
        (.lit 1)).evalB B σ =
          some (prev + twice - 1) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) esum
        (evalB_lit hB)
        (by simpa only [hprevσ, htwiceσ,
          Bop.apply_sub, Bop.apply_add]
          using hfirst))
  let υ := σ.setVar "source.arg0"
    (prev + twice - 1)
  have hrFirst : Run B
      (.assign "source.arg0"
        (.sub
          (.add (.var "unary.prevRowBase")
            (.var "unary.twiceThreshold"))
          (.lit 1)))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      Run.assign efirst
  have hrowυ : υ.vars "unary.row" = row := by
    simp [υ, hrowσ]
  have erow := evalCellVar B υ
    "unary.row" row hrow hrowυ
  have esecond :
      (Expr.sub (.var "unary.row") (.lit 1)).evalB B υ =
        some (row - 1) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) erow
        (evalB_lit hB)
        (by simpa only [hrowυ,
          Bop.apply_sub] using hsecond))
  let τ := υ.setVar "source.arg1" (row - 1)
  have hrSecond : Run B
      (.assign "source.arg1"
        (.sub (.var "unary.row") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign esecond
  exact ⟨τ,
    by simpa [putThresholdAndOperands] using
      hrFirst.seq hrSecond,
    by simp [τ, υ],
    by simp [τ],
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

theorem putThresholdOrOperands_spec
    (B prev current twice : ℕ)
    (hB : 1 < B)
    (hprev : prev < B)
    (hcurrent : current < B)
    (htwice : twice < B)
    (hprevSum : prev + twice < B)
    (hfirst : prev + twice + 1 < B)
    (hsecond : current + twice < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.prevRowBase" = prev ∧
        σ.vars "unary.rowBase" = current ∧
        σ.vars "unary.twiceThreshold" = twice)
      putThresholdOrOperands
      (fun σ τ =>
        τ.vars "source.arg0" =
          prev + twice + 1 ∧
        τ.vars "source.arg1" =
          current + twice ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      12 := by
  intro σ ⟨hprevσ, hcurrentσ,
    htwiceσ⟩
  have eprev := evalCellVar B σ
    "unary.prevRowBase" prev hprev hprevσ
  have etwice := evalCellVar B σ
    "unary.twiceThreshold" twice
    htwice htwiceσ
  have eprevSum :
      (Expr.add (.var "unary.prevRowBase")
        (.var "unary.twiceThreshold")).evalB B σ =
          some (prev + twice) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eprev etwice
        (by simpa only [hprevσ,
          htwiceσ, Bop.apply_add]
          using hprevSum))
  have efirst :
      (Expr.add
        (.add (.var "unary.prevRowBase")
          (.var "unary.twiceThreshold"))
        (.lit 1)).evalB B σ =
          some (prev + twice + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eprevSum
        (evalB_lit hB)
        (by simpa only [hprevσ, htwiceσ,
          Bop.apply_add] using hfirst))
  let υ := σ.setVar "source.arg0"
    (prev + twice + 1)
  have hrFirst : Run B
      (.assign "source.arg0"
        (.add
          (.add (.var "unary.prevRowBase")
            (.var "unary.twiceThreshold"))
          (.lit 1)))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      Run.assign efirst
  have hcurrentυ : υ.vars "unary.rowBase" =
      current := by simp [υ, hcurrentσ]
  have htwiceυ : υ.vars "unary.twiceThreshold" =
      twice := by simp [υ, htwiceσ]
  have ecurrent := evalCellVar B υ
    "unary.rowBase" current
    hcurrent hcurrentυ
  have etwiceυ := evalCellVar B υ
    "unary.twiceThreshold" twice
    htwice htwiceυ
  have esecond :
      (Expr.add (.var "unary.rowBase")
        (.var "unary.twiceThreshold")).evalB B υ =
          some (current + twice) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ecurrent etwiceυ
        (by simpa only [hcurrentυ,
          htwiceυ, Bop.apply_add]
          using hsecond))
  let τ := υ.setVar "source.arg1"
    (current + twice)
  have hrSecond : Run B
      (.assign "source.arg1"
        (.add (.var "unary.rowBase")
          (.var "unary.twiceThreshold")))
      υ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign esecond
  exact ⟨τ,
    (by simpa [putThresholdOrOperands] using
      ((hrFirst.seq hrSecond).mono (by omega))),
    by simp [τ, υ],
    by simp [τ],
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

end StrongSpernerUnaryThresholdOperandLeavesRAM
end FairDivision.FE.Hardness
