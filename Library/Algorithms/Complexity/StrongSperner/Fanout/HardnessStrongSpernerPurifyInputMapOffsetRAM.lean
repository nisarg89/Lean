import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyCopyWireNumeric
import Lax808846Proofs.Spec
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical flattened input and PURIFY row offsets

The map writer traverses unary positions inside copy indices. Two
fixed RAM assignments compute the flattened input-array index and the
first wire address of that unary input's PURIFY chain.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapOffsetRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def preparePurifyInputMapOffsets : Com :=
  .seq
    (.assign "raw.gate.i"
      (.add (.var "copy.unary")
        (.mul (.var "copy.input.count")
          (.var "copy.index"))))
    (.assign "copy.input.rowBase"
      (.add (.var "copy.rootBase")
        (.mul (.var "copy.pairWidth")
          (.var "copy.unary"))))

theorem preparePurifyInputMapOffsets_spec
    (B n q u copy : ℕ)
    (hB : 0 < B)
    (hnB : n < B) (hqB : q < B)
    (huB : u < B) (hcopyB : copy < B)
    (hrootB : 12 + 2 * n < B)
    (hwidthB : q * 2 < B)
    (hproductB : n * copy < B)
    (hflatB : u + n * copy < B)
    (hrowProductB : (q * 2) * u < B)
    (hrowB :
      (12 + 2 * n) + (q * 2) * u < B) :
    Spec B
      (fun σ =>
        σ.vars "copy.input.count" = n ∧
        σ.vars "copy.index" = copy ∧
        σ.vars "copy.unary" = u ∧
        σ.vars "copy.rootBase" =
          12 + 2 * n ∧
        σ.vars "copy.pairWidth" = q * 2)
      preparePurifyInputMapOffsets
      (fun σ τ =>
        τ.vars "raw.gate.i" =
          u + n * copy ∧
        τ.vars "copy.input.rowBase" =
          (12 + 2 * n) + (q * 2) * u ∧
        τ.vars "copy.index" = copy ∧
        τ.vars "copy.unary" = u ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      12 := by
  intro σ ⟨hn, hcopy, hu, hroot, hwidth⟩
  have eu : (Expr.var "copy.unary").evalB B σ =
      some u := by
    simpa [hu] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.unary")
        (by simpa [hu] using huB))
  have en :
      (Expr.var "copy.input.count").evalB B σ =
        some n := by
    simpa [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.input.count")
        (by simpa [hn] using hnB))
  have ec : (Expr.var "copy.index").evalB B σ =
      some copy := by
    simpa [hcopy] using
      (evalB_var (B := B) (σ := σ)
        (x := "copy.index")
        (by simpa [hcopy] using hcopyB))
  have eproduct :
      (Expr.mul (.var "copy.input.count")
        (.var "copy.index")).evalB B σ =
          some (n * copy) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) en ec
        (by simpa only [hn, hcopy,
            Bop.apply_mul] using hproductB))
  have eflat :
      (Expr.add (.var "copy.unary")
        (.mul (.var "copy.input.count")
          (.var "copy.index"))).evalB B σ =
            some (u + n * copy) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eu eproduct
        (by simpa only [hu, hn, hcopy,
            Bop.apply_add, Bop.apply_mul]
          using hflatB))
  let υ := σ.setVar "raw.gate.i"
    (u + n * copy)
  have hrFlat : Run B
      (.assign "raw.gate.i"
        (.add (.var "copy.unary")
          (.mul (.var "copy.input.count")
            (.var "copy.index"))))
      σ υ 6 := by
    simpa [υ, Expr.size] using
      Run.assign eflat
  have hrootυ : υ.vars "copy.rootBase" =
      12 + 2 * n := by
    simpa [υ] using hroot
  have hwidthυ : υ.vars "copy.pairWidth" =
      q * 2 := by
    simpa [υ] using hwidth
  have huυ : υ.vars "copy.unary" = u := by
    simpa [υ] using hu
  have eroot :
      (Expr.var "copy.rootBase").evalB B υ =
        some (12 + 2 * n) := by
    simpa [hrootυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "copy.rootBase")
        (by simpa [hrootυ] using hrootB))
  have ewidth :
      (Expr.var "copy.pairWidth").evalB B υ =
        some (q * 2) := by
    simpa [hwidthυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "copy.pairWidth")
        (by simpa [hwidthυ] using hwidthB))
  have euυ : (Expr.var "copy.unary").evalB B υ =
      some u := by
    simpa [huυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "copy.unary")
        (by simpa [huυ] using huB))
  have erowProduct :
      (Expr.mul (.var "copy.pairWidth")
        (.var "copy.unary")).evalB B υ =
          some ((q * 2) * u) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) ewidth euυ
        (by simpa only [hwidthυ,
            huυ, Bop.apply_mul]
          using hrowProductB))
  have erow :
      (Expr.add (.var "copy.rootBase")
        (.mul (.var "copy.pairWidth")
          (.var "copy.unary"))).evalB B υ =
            some ((12 + 2 * n) +
              (q * 2) * u) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) eroot erowProduct
        (by simpa only [hrootυ,
            hwidthυ, huυ, Bop.apply_add,
            Bop.apply_mul] using hrowB))
  let τ := υ.setVar "copy.input.rowBase"
    ((12 + 2 * n) + (q * 2) * u)
  have hrRow : Run B
      (.assign "copy.input.rowBase"
        (.add (.var "copy.rootBase")
          (.mul (.var "copy.pairWidth")
            (.var "copy.unary"))))
      υ τ 6 := by
    simpa [τ, Expr.size] using
      Run.assign erow
  exact ⟨τ,
    by simpa [preparePurifyInputMapOffsets]
      using hrFlat.seq hrRow,
    by simp [τ, υ],
    by simp [τ],
    by simpa [τ, υ] using hcopy,
    by simpa [τ, υ] using hu,
    by simp [τ, υ],
    by simp [τ, υ],
    by simp [τ, υ]⟩

end StrongSpernerPurifyInputMapOffsetRAM
end FairDivision.FE.Hardness
