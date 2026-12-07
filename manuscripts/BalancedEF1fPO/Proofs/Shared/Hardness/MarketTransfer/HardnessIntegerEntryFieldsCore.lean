import Lax808846Proofs.Spec
import Mathlib.Tactic

/-! # Original sign/unit-denominator setup command and proof, shared once -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedEntryRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Set the sign and unit denominator, leaving the category and row
registers untouched. -/
def setSignAndUnitDenominator (sign : ℕ) : Com :=
  .seq (.assign "rat.s" (.lit sign))
    (.assign "rat.d" (.lit 1))

theorem setSignAndUnitDenominator_spec
    (B sign : ℕ) (hB : 1 < B) (hsign : sign ≤ 1) :
    Spec B
      (fun _ => True)
      (setSignAndUnitDenominator sign)
      (fun σ τ =>
        τ.vars "rat.s" = sign ∧
        τ.vars "rat.d" = 1 ∧
        τ.vars "copy.T" = σ.vars "copy.T" ∧
        τ.vars "copy.tag" = σ.vars "copy.tag" ∧
        τ.vars "copy.r" = σ.vars "copy.r" ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      4 := by
  intro σ _
  have hsB : sign < B := by omega
  let υ := σ.setVar "rat.s" sign
  have hrSign : Run B (.assign "rat.s" (.lit sign))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hsB))
  let τ := υ.setVar "rat.d" 1
  have hrDen : Run B (.assign "rat.d" (.lit 1))
      υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := υ) hB))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simpa [setSignAndUnitDenominator] using hrSign.seq hrDen
  · simp [τ, υ]
  · simp [τ]
  · simp [τ, υ]
  · simp [τ, υ]
  · simp [τ, υ]

end FairDivision.FE.Hardness.ExpandedEntryRegistersRAM
