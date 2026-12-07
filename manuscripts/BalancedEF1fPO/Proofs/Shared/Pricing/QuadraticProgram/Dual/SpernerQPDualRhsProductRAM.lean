import Lax109476Proofs.RamFractionInterface
import Lax109476Proofs.RamResultNegation
import Mathlib.Tactic

/-!
# Exact costed negative product for a dual FE RHS entry

The dual manuscript inequality has lower RHS `weight_i * v_ig`.
The Lax LP stores its negative. This reusable arithmetic leaf accepts
canonical left/right rational registers and emits the exact negative
product, with the pinned fraction multiplication and sign flip both costed.
The preceding RAM leaves must load the weight and valuation registers.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPDualRhsProductRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

def negativeProduct : Com :=
  .seq multiplyFraction
    Lax109476Proofs.RamResultNegation.negateResult

theorem negativeProduct_spec (B M : ℕ) (weight value : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hw : Height weight M) (hv : Height value M) :
    Spec B
      (fun σ => LeftValue weight σ ∧ RightValue value σ)
      negativeProduct
      (fun _ τ => FractionOutput (-(weight * value)) τ)
      (72 * M.size + 68) := by
  have h1 : 1 < B := by omega
  intro σ hσ
  obtain ⟨τ, hr₁, hproduct⟩ :=
    (multiply_spec B M weight value hB hw hv) σ hσ
  obtain ⟨υ, hr₂, hneg⟩ :=
    (Lax109476Proofs.RamResultNegation.negateResult_spec
      B (weight * value) h1) τ hproduct
  have hClock : (72*M.size+64)+4=72*M.size+68 := by omega
  have hRun : Run B negativeProduct σ υ (72*M.size+68) := by
    simpa only [negativeProduct,hClock] using hr₁.seq hr₂
  exact ⟨υ,hRun,hneg⟩

end FairDivision.FE.SpernerQPDualRhsProductRAM
