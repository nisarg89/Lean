import ArithmeticPrograms.Rational.RamStoredRationalFrame
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# Reusable costed product of two stored exact rationals

The FE caller's local-ball radius uses a fixed number of rational
products. This adapter reuses Lax's bounded multiplication and saves
the reduced result under a caller-chosen scalar name.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamStoredRationalProduct

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization.RamStoredRationalFrame

/-- Fixed scalar operation, independent of the two rational values. -/
def multiplyStored (x y dst : String) : Com :=
  .seq (readLeft x)
    (.seq (readRight y)
      (.seq Lax109476Proofs.RamRational.multiplyFraction
        (save dst)))

theorem multiplyStored_spec (B M : ℕ)
    (x y dst : String) (a b : ℚ)
    (hB : 2 * M ^ 2 + 3 < B)
    (ha : Height a M) (hb : Height b M)
    (hx : Lax109476Proofs.RamCopy.Disjoint x "left")
    (hy : Lax109476Proofs.RamCopy.Disjoint y "right")
    (hframe : ∀ s ∈ [".s", ".n", ".d"],
      y ++ s ∉ (readLeft x).wvars)
    (hdst : ∀ s ∈ [".s", ".n", ".d"],
      ∀ t ∈ [".s", ".n", ".d"],
        dst ++ s ≠ "rat" ++ t) :
    Spec B
      (fun σ => Value x a σ ∧ Value y b σ)
      (multiplyStored x y dst)
      (fun _ τ => Value dst (a * b) τ)
      (72 * M.size + 82) := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  have hproduct : Height (a * b) (M * M) :=
    height_mul a b M M ha hb
  have hproductB : M * M < B := by nlinarith
  intro σ ⟨haσ, hbσ⟩
  obtain ⟨υ, hleftRun, hleft⟩ :=
    (readLeft_spec B x a h1
      (ha.1.trans_lt hMB) (ha.2.trans_lt hMB) hx)
      σ haσ
  have hbυ : Value y b υ :=
    value_frame hleftRun
      (hframe ".s" (by simp))
      (hframe ".n" (by simp))
      (hframe ".d" (by simp)) hbσ
  obtain ⟨θ, hrightRun, hright⟩ :=
    (readRight_spec B y b h1
      (hb.1.trans_lt hMB) (hb.2.trans_lt hMB) hy)
      υ hbυ
  have hleftθ : LeftValue a θ := by
    simpa only [LeftValue,
      hrightRun.frame_var "left.s" (by simp [readRight, Com.wvars]),
      hrightRun.frame_var "left.n" (by simp [readRight, Com.wvars]),
      hrightRun.frame_var "left.d" (by simp [readRight, Com.wvars])] using hleft
  obtain ⟨ρ, hmulRun, hresult⟩ :=
    (multiply_spec B M a b hB ha hb) θ ⟨hleftθ, hright⟩
  obtain ⟨τ, hsaveRun, hdstτ⟩ :=
    (save_spec B dst (a * b) h1
      (hproduct.1.trans_lt hproductB)
      (hproduct.2.trans_lt hproductB) hdst) ρ hresult
  have hrun := hleftRun.seq (hrightRun.seq
    (hmulRun.seq hsaveRun))
  exact ⟨τ, hrun.mono (by omega), hdstτ⟩

end FairDivision.Optimization.RamStoredRationalProduct
