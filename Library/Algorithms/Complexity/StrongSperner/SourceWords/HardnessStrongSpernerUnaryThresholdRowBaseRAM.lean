import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdCellRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed current and previous row-base arithmetic

A threshold row has `M+1` cells and two gates per cell. The fixed
command computes the beginning of the current and previous rows using
a precomputed stride `2*(M+1)`. The predecessor is truncated at zero,
which gives the harmless previous-row base `M` for row zero.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdRowBaseRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdInteriorNumbers

def prepareUnaryThresholdRowBases : Com :=
  .seq
    (.assign "unary.rowBase"
      (.add (.var "unary.M")
        (.mul (.var "unary.rowStride")
          (.var "unary.row"))))
    (.assign "unary.prevRowBase"
      (.add (.var "unary.M")
        (.mul (.var "unary.rowStride")
          (.sub (.var "unary.row")
            (.lit 1)))))

theorem prepareUnaryThresholdRowBases_spec
    (B M k : ℕ)
    (hB : 1 < B)
    (hM : M < B) (hk : k < B)
    (hstride : 2 * (M + 1) < B)
    (hcurrentProduct :
      (2 * (M + 1)) * k < B)
    (hcurrent :
      thresholdCurrentRowBase M k < B)
    (hpreviousProduct :
      (2 * (M + 1)) * (k - 1) < B)
    (hprevious :
      thresholdPreviousRowBase M k < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.M" = M ∧
        σ.vars "unary.rowStride" =
          2 * (M + 1) ∧
        σ.vars "unary.row" = k)
      prepareUnaryThresholdRowBases
      (fun σ τ =>
        τ.vars "unary.rowBase" =
          thresholdCurrentRowBase M k ∧
        τ.vars "unary.prevRowBase" =
          thresholdPreviousRowBase M k ∧
        τ.vars "unary.row" = k ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      14 := by
  intro σ ⟨hMσ, hstrideσ, hkσ⟩
  have eM : (Expr.var "unary.M").evalB B σ =
      some M := by
    simpa [hMσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.M")
        (by simpa [hMσ] using hM))
  have eStride :
      (Expr.var "unary.rowStride").evalB B σ =
        some (2 * (M + 1)) := by
    simpa [hstrideσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.rowStride")
        (by simpa [hstrideσ] using hstride))
  have eRow : (Expr.var "unary.row").evalB B σ =
      some k := by
    simpa [hkσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.row")
        (by simpa [hkσ] using hk))
  have eProduct :
      (Expr.mul (.var "unary.rowStride")
        (.var "unary.row")).evalB B σ =
          some ((2 * (M + 1)) * k) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eStride eRow
        (by simpa only [hstrideσ,
          hkσ, Bop.apply_mul]
          using hcurrentProduct))
  have eCurrent :
      (Expr.add (.var "unary.M")
        (.mul (.var "unary.rowStride")
          (.var "unary.row"))).evalB B σ =
            some (thresholdCurrentRowBase M k) := by
    simpa only [Bop.apply_add,
      thresholdCurrentRowBase,
      Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using
      (evalB_bin (op := .add) eM eProduct
        (by simpa only [hMσ, hstrideσ,
          hkσ, Bop.apply_add, Bop.apply_mul,
          thresholdCurrentRowBase,
          Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm]
          using hcurrent))
  let υ := σ.setVar "unary.rowBase"
    (thresholdCurrentRowBase M k)
  have hrCurrent : Run B
      (.assign "unary.rowBase"
        (.add (.var "unary.M")
          (.mul (.var "unary.rowStride")
            (.var "unary.row"))))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      Run.assign eCurrent
  have hMυ : υ.vars "unary.M" = M := by
    simp [υ, hMσ]
  have hstrideυ : υ.vars "unary.rowStride" =
      2 * (M + 1) := by
    simp [υ, hstrideσ]
  have hkυ : υ.vars "unary.row" = k := by
    simp [υ, hkσ]
  have eMυ : (Expr.var "unary.M").evalB B υ =
      some M := by
    simpa [hMυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "unary.M")
        (by simpa [hMυ] using hM))
  have eStrideυ :
      (Expr.var "unary.rowStride").evalB B υ =
        some (2 * (M + 1)) := by
    simpa [hstrideυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "unary.rowStride")
        (by simpa [hstrideυ] using hstride))
  have eRowυ : (Expr.var "unary.row").evalB B υ =
      some k := by
    simpa [hkυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "unary.row")
        (by simpa [hkυ] using hk))
  have eOne : (Expr.lit 1).evalB B υ =
      some 1 := evalB_lit hB
  have ePrevIndex :
      (Expr.sub (.var "unary.row")
        (.lit 1)).evalB B υ =
          some (k - 1) := by
    simpa only [Bop.apply_sub] using
      (evalB_bin (op := .sub) eRowυ eOne
        (by simpa only [hkυ,
          Bop.apply_sub] using
          (by omega : k - 1 < B)))
  have ePrevProduct :
      (Expr.mul (.var "unary.rowStride")
        (.sub (.var "unary.row")
          (.lit 1))).evalB B υ =
          some ((2 * (M + 1)) * (k - 1)) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eStrideυ ePrevIndex
        (by simpa only [hstrideυ,
          hkυ, Bop.apply_mul,
          Bop.apply_sub]
          using hpreviousProduct))
  have ePrevious :
      (Expr.add (.var "unary.M")
        (.mul (.var "unary.rowStride")
          (.sub (.var "unary.row")
            (.lit 1)))).evalB B υ =
              some (thresholdPreviousRowBase M k) := by
    simpa only [Bop.apply_add,
      thresholdPreviousRowBase,
      Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using
      (evalB_bin (op := .add) eMυ ePrevProduct
        (by simpa only [hMυ, hstrideυ,
          hkυ, Bop.apply_add, Bop.apply_mul,
          Bop.apply_sub,
          thresholdPreviousRowBase,
          Nat.mul_assoc, Nat.mul_comm,
          Nat.mul_left_comm]
          using hprevious))
  let τ := υ.setVar "unary.prevRowBase"
    (thresholdPreviousRowBase M k)
  have hrPrevious : Run B
      (.assign "unary.prevRowBase"
        (.add (.var "unary.M")
          (.mul (.var "unary.rowStride")
            (.sub (.var "unary.row")
              (.lit 1)))))
      υ τ 8 := by
    simpa [τ, Expr.size] using
      Run.assign ePrevious
  exact ⟨τ,
    by simpa [prepareUnaryThresholdRowBases]
      using hrCurrent.seq hrPrevious,
    by simp [τ, υ],
    by simp [τ],
    by simp [τ, υ, hkσ],
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

end StrongSpernerUnaryThresholdRowBaseRAM
end FairDivision.FE.Hardness
