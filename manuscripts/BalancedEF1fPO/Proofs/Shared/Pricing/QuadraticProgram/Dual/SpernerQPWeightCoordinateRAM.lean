import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPWeightSlopeRAM
import Lax109476Proofs.RamReadBody
import Mathlib.Tactic

/-!
# Costed affine FE shifted weight at one agent

Given the common slope `1-n*rho` and one agent's `w_i` in canonical
fraction registers, this fixed command computes `slope*w_i + rho`.
The singleton `fe.rho` array supplies the intercept. The caller sets
`vec.i=0` after loading `w_i` so that the intercept read is in bounds.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPWeightCoordinateRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open SpernerQPWeightSlopeRAM

def weightCoordinate : Com :=
  .seq multiplyFraction
    (.seq resultToLeft
      (.seq (loadRight "fe.rho") addFraction))

theorem weightCoordinate_spec (B M : ℕ)
    (slope w rho : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (hslope : Height slope M)
    (hw : Height w M) (hrho : Height rho M)
    (hproduct : Height (slope * w) M) :
    Spec B
      (fun σ => LeftValue slope σ ∧ RightValue w σ ∧
        Represents "fe.rho" [rho] σ ∧ σ.vars "vec.i" = 0)
      weightCoordinate
      (fun _ τ => FractionOutput (slope * w + rho) τ)
      (144 * M.size + 175) := by
  have h1 : 1 < B := by omega
  have hMB : M < B := by nlinarith
  intro σ ⟨hleft, hright, hrep, hi⟩
  obtain ⟨τ₁, hr₁, hproductOut⟩ :=
    (multiply_spec B M slope w hB hslope hw)
      σ ⟨hleft, hright⟩
  obtain ⟨τ₂, hr₂, hleft₂⟩ :=
    (resultToLeft_spec B (slope * w) h1
      (hproduct.1.trans_lt hMB)
      (hproduct.2.trans_lt hMB)) τ₁ hproductOut
  have hrep₂ : Represents "fe.rho" [rho] τ₂ :=
    Lax109476Proofs.RamReadBody.represents_frame
      "fe.rho" [rho] hrep (hr₁.seq hr₂) (by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> decide)
  have hi₂ : τ₂.vars "vec.i" = 0 :=
    ((hr₁.seq hr₂).frame_var "vec.i" (by decide)).trans hi
  obtain ⟨τ₃, hr₃, hrightOut⟩ :=
    (loadRight_spec B "fe.rho" [rho] 0
      (by simp) h1 (by omega)
      (hrho.1.trans_lt hMB) (hrho.2.trans_lt hMB))
      τ₂ ⟨hrep₂, hi₂⟩
  have hleft₃ : LeftValue (slope * w) τ₃ :=
    left_frame hr₃ hleft₂ (by decide) (by decide) (by decide)
  have hright₃ : RightValue rho τ₃ :=
    rightValue_of_output rho τ₃ (by simpa using hrightOut)
  obtain ⟨τ₄, hr₄, hresult⟩ :=
    (add_spec B M (slope * w) rho hB hproduct hrho)
      τ₃ ⟨hleft₃, hright₃⟩
  refine ⟨τ₄, ?_, hresult⟩
  have hrun := hr₁.seq (hr₂.seq (hr₃.seq hr₄))
  simpa only [weightCoordinate, Nat.add_assoc] using
    hrun.mono (K' := 144 * M.size + 175) (by omega)

end FairDivision.FE.SpernerQPWeightCoordinateRAM
