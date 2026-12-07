import ArithmeticPrograms.Rational.RamStoredRationalFrame
import Lax109476Proofs.RamFractionInterface
import Mathlib.Tactic

/-!
# Reusable costed inverse of a stored rational

This is the Lax exact inversion routine with source and destination
scalar names around it. It preserves the canonical reduced spelling of
the result. FE radius denominators are separately proved positive.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamStoredRationalInverse

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RationalArithmeticBounds

/-- One fixed scalar inverse. -/
def invertStored (src dst : String) : Com :=
  .seq (readLeft src)
    (.seq Lax109476Proofs.RamRational.invertFraction
      (save dst))

theorem invertStored_spec (B M : ℕ)
    (src dst : String) (q : ℚ)
    (hB : 1 < B) (hMB : M < B)
    (hq : Height q M)
    (hsrc : Lax109476Proofs.RamCopy.Disjoint src "left")
    (hdst : ∀ s ∈ [".s", ".n", ".d"],
      ∀ t ∈ [".s", ".n", ".d"],
        dst ++ s ≠ "rat" ++ t) :
    Spec B (Value src q) (invertStored src dst)
      (fun _ τ => Value dst q⁻¹ τ)
      (36 * M.size + 52) := by
  intro σ hσ
  obtain ⟨υ, hleftRun, hleft⟩ :=
    (readLeft_spec B src q hB
      (hq.1.trans_lt hMB) (hq.2.trans_lt hMB) hsrc)
      σ hσ
  obtain ⟨θ, hinvRun, hresult⟩ :=
    (invert_spec B M q hB hMB hq) υ hleft
  have hqInv : Height q⁻¹ M := height_inv q M hq
  obtain ⟨τ, hsaveRun, hvalue⟩ :=
    (save_spec B dst q⁻¹ hB
      (hqInv.1.trans_lt hMB)
      (hqInv.2.trans_lt hMB) hdst) θ hresult
  have hr := hleftRun.seq (hinvRun.seq hsaveRun)
  exact ⟨τ, hr.mono (by omega), hvalue⟩

end FairDivision.Optimization.RamStoredRationalInverse
