import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPUnitCoefficientRAM
import Mathlib.Tactic

/-!
# Exact unit entries in the padded multiplier matrix blocks

The multiplier and inactive-zero families compare their local base-row
number to the multiplier column's index after subtracting the primal
coordinate offset.  These commands return canonical `0`, `1`, or `-1`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTUnitMatrixRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational

def setUnitIndices : Com :=
  .seq (.assign "base.a" (.var "padded.local"))
    (.assign "base.b"
      (.sub (.var "base.unsplitCol") (.var "padded.V")))

def positiveUnit : Com :=
  .seq setUnitIndices SpernerQPUnitCoefficientRAM.positiveDelta

def negativeUnit : Com :=
  .seq setUnitIndices SpernerQPUnitCoefficientRAM.negativeDelta

private theorem setUnitIndices_spec (B a c V : ℕ)
    (haB : a < B) (hcB : c < B) (hVB : V < B)
    (hVc : V ≤ c) :
    Spec B
      (fun σ => σ.vars "padded.local" = a ∧
        σ.vars "base.unsplitCol" = c ∧
        σ.vars "padded.V" = V)
      setUnitIndices
      (fun _ τ => τ.vars "base.a" = a ∧
        τ.vars "base.b" = c - V)
      6 := by
  intro σ ⟨ha, hc, hV⟩
  have heA : (Expr.var "padded.local").evalB B σ = some a := by
    simpa only [ha] using
      (evalB_var (B := B) (σ := σ) (x := "padded.local")
        (by rw [ha]; exact haB))
  let υ := σ.setVar "base.a" a
  have hr₁ : Run B (.assign "base.a" (.var "padded.local"))
      σ υ 2 := by
    simpa only [υ, Expr.size] using Run.assign heA
  have hcu : υ.vars "base.unsplitCol" = c := by
    simpa [υ, Env.setVar] using hc
  have hVu : υ.vars "padded.V" = V := by
    simpa [υ, Env.setVar] using hV
  have heC : (Expr.var "base.unsplitCol").evalB B υ = some c := by
    simpa only [hcu] using
      (evalB_var (B := B) (σ := υ) (x := "base.unsplitCol")
        (by rw [hcu]; exact hcB))
  have heV : (Expr.var "padded.V").evalB B υ = some V := by
    simpa only [hVu] using
      (evalB_var (B := B) (σ := υ) (x := "padded.V")
        (by rw [hVu]; exact hVB))
  have heSub :
      (Expr.sub (.var "base.unsplitCol") (.var "padded.V")).evalB
        B υ = some (c - V) := by
    apply evalB_bin heC heV
    simpa only [Bop.apply_sub] using
      (show c - V < B from (Nat.sub_le _ _).trans_lt hcB)
  let τ := υ.setVar "base.b" (c - V)
  have hr₂ : Run B
      (.assign "base.b"
        (.sub (.var "base.unsplitCol") (.var "padded.V")))
      υ τ 4 := by
    simpa only [τ, Expr.size] using Run.assign heSub
  exact ⟨τ, by simpa only [setUnitIndices] using hr₁.seq hr₂,
    by simp [τ, υ, Env.setVar],
    by simp [τ, Env.setVar]⟩

theorem positiveUnit_spec (B a c V : ℕ)
    (hB : 1 < B) (haB : a < B) (hcB : c < B)
    (hVB : V < B) (hVc : V ≤ c) :
    Spec B
      (fun σ => σ.vars "padded.local" = a ∧
        σ.vars "base.unsplitCol" = c ∧
        σ.vars "padded.V" = V)
      positiveUnit
      (fun _ τ => FractionOutput
        (if a = c - V then (1 : ℚ) else 0) τ)
      22 := by
  intro σ hσ
  obtain ⟨υ, hr₁, ha, hb⟩ :=
    (setUnitIndices_spec B a c V haB hcB hVB hVc) σ hσ
  obtain ⟨τ, hr₂, hout, _, _⟩ :=
    (SpernerQPUnitCoefficientRAM.positiveDelta_spec
      B a (c - V) hB haB
      ((Nat.sub_le _ _).trans_lt hcB)) υ ⟨ha, hb⟩
  exact ⟨τ, by simpa only [positiveUnit] using hr₁.seq hr₂,
    hout⟩

theorem negativeUnit_spec (B a c V : ℕ)
    (hB : 1 < B) (haB : a < B) (hcB : c < B)
    (hVB : V < B) (hVc : V ≤ c) :
    Spec B
      (fun σ => σ.vars "padded.local" = a ∧
        σ.vars "base.unsplitCol" = c ∧
        σ.vars "padded.V" = V)
      negativeUnit
      (fun _ τ => FractionOutput
        (if a = c - V then (-1 : ℚ) else 0) τ)
      22 := by
  intro σ hσ
  obtain ⟨υ, hr₁, ha, hb⟩ :=
    (setUnitIndices_spec B a c V haB hcB hVB hVc) σ hσ
  obtain ⟨τ, hr₂, hout, _, _⟩ :=
    (SpernerQPUnitCoefficientRAM.negativeDelta_spec
      B a (c - V) hB haB
      ((Nat.sub_le _ _).trans_lt hcB)) υ ⟨ha, hb⟩
  exact ⟨τ, by simpa only [negativeUnit] using hr₁.seq hr₂,
    hout⟩

end FairDivision.FE.SpernerQPPaddedKKTUnitMatrixRAM
