import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyDescriptorRowRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed scalar setup for a physical PURIFY descriptor row

The outer unary-input loop keeps its flattened index. These two RAM
assignments derive the old root-cycle wire and first new chain-wire
address for that index.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyDescriptorRowSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def preparePurifyDescriptorRow : Com :=
  .seq
    (.assign "base.root"
      (.add (.lit 12)
        (.mul (.lit 2) (.var "base.unary"))))
    (.assign "base.row"
      (.add (.var "base.wireStart")
        (.mul (.var "base.pairWidth")
          (.var "base.unary"))))

theorem preparePurifyDescriptorRow_spec
    (B n q u : ℕ)
    (hB : 12 < B) (hu : u < B)
    (hstart : 12 + 2 * n < B)
    (hwidth : q * 2 < B)
    (hroot : 12 + 2 * u < B)
    (hrootProduct : 2 * u < B)
    (hrowProduct : (q * 2) * u < B)
    (hrow : (12 + 2 * n) +
      (q * 2) * u < B) :
    Spec B
      (fun σ =>
        σ.vars "base.unary" = u ∧
        σ.vars "base.wireStart" =
          12 + 2 * n ∧
        σ.vars "base.pairWidth" = q * 2)
      preparePurifyDescriptorRow
      (fun σ τ =>
        τ.vars "base.root" = 12 + 2 * u ∧
        τ.vars "base.row" =
          (12 + 2 * n) + (q * 2) * u ∧
        τ.vars "base.unary" = u ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      12 := by
  intro σ ⟨huσ, hstartσ, hwidthσ⟩
  have eu : (Expr.var "base.unary").evalB B σ =
      some u := by
    simpa [huσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "base.unary")
        (by simpa [huσ] using hu))
  have e12 : (Expr.lit 12).evalB B σ =
      some 12 := evalB_lit hB
  have e2 : (Expr.lit 2).evalB B σ =
      some 2 := evalB_lit (by omega)
  have eRootProduct :
      (Expr.mul (.lit 2) (.var "base.unary")).evalB B σ =
        some (2 * u) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) e2 eu
        (by simpa only [huσ, Bop.apply_mul]
          using hrootProduct))
  have eRoot :
      (Expr.add (.lit 12)
        (.mul (.lit 2) (.var "base.unary"))).evalB B σ =
        some (12 + 2 * u) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) e12 eRootProduct
        (by simpa only [huσ, Bop.apply_add,
          Bop.apply_mul] using hroot))
  let υ := σ.setVar "base.root" (12 + 2 * u)
  have hrRoot : Run B
      (.assign "base.root"
        (.add (.lit 12)
          (.mul (.lit 2) (.var "base.unary"))))
      σ υ 6 := by
    simpa [υ, Expr.size] using Run.assign eRoot
  have hstartυ : υ.vars "base.wireStart" =
      12 + 2 * n := by simp [υ, hstartσ]
  have hwidthυ : υ.vars "base.pairWidth" =
      q * 2 := by simp [υ, hwidthσ]
  have huυ : υ.vars "base.unary" = u := by
    simp [υ, huσ]
  have eStart :
      (Expr.var "base.wireStart").evalB B υ =
        some (12 + 2 * n) := by
    simpa [hstartυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "base.wireStart")
        (by simpa [hstartυ] using hstart))
  have eWidth :
      (Expr.var "base.pairWidth").evalB B υ =
        some (q * 2) := by
    simpa [hwidthυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "base.pairWidth")
        (by simpa [hwidthυ] using hwidth))
  have euυ : (Expr.var "base.unary").evalB B υ =
      some u := by
    simpa [huυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "base.unary")
        (by simpa [huυ] using hu))
  have eRowProduct :
      (Expr.mul (.var "base.pairWidth")
        (.var "base.unary")).evalB B υ =
          some ((q * 2) * u) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) eWidth euυ
        (by simpa only [hwidthυ, huυ,
          Bop.apply_mul] using hrowProduct))
  have eRow :
      (Expr.add (.var "base.wireStart")
        (.mul (.var "base.pairWidth")
          (.var "base.unary"))).evalB B υ =
          some ((12 + 2 * n) +
            (q * 2) * u) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eStart eRowProduct
        (by simpa only [hstartυ, hwidthυ,
          huυ, Bop.apply_add, Bop.apply_mul]
          using hrow))
  let τ := υ.setVar "base.row"
    ((12 + 2 * n) + (q * 2) * u)
  have hrRow : Run B
      (.assign "base.row"
        (.add (.var "base.wireStart")
          (.mul (.var "base.pairWidth")
            (.var "base.unary"))))
      υ τ 6 := by
    simpa [τ, Expr.size] using Run.assign eRow
  exact ⟨τ,
    by simpa [preparePurifyDescriptorRow] using
      hrRoot.seq hrRow,
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ, huσ],
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

end StrongSpernerPurifyDescriptorRowSetupRAM
end FairDivision.FE.Hardness
