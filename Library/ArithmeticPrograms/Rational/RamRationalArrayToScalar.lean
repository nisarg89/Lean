import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamRationalScalars
import Mathlib.Tactic

/-!
# Load one represented rational array entry into a named scalar

The FE label arithmetic uses several exact rational inputs per ordered
agent pair. This generic command loads one canonical triple from Lax's
parallel arrays and stores it under a stable scalar name. Its proof only
needs the value's word guard and does not depend on the array dimension.


-/

set_option autoImplicit false

namespace FairDivision.Optimization.RamRationalArrayToScalar

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars

/-- One exact rational array-to-scalar transfer. -/
def loadNamed (source target : String) : Com :=
  .seq (Lax109476Proofs.RamArrayResult.load source)
    (save target)

/-- The transfer costs a constant number of IMP+ instructions. -/
theorem loadNamed_spec (B : ℕ) (source target : String)
    (xs : List ℚ) (i : ℕ) (hi : i < xs.length)
    (hB : 1 < B) (hiB : i < B)
    (hn : xs[i].num.natAbs < B)
    (hd : xs[i].den < B)
    (hdisjoint : ∀ s ∈ [".s", ".n", ".d"],
      ∀ t ∈ [".s", ".n", ".d"], target ++ s ≠ "rat" ++ t) :
    Spec B
      (fun σ => Represents source xs σ ∧ σ.vars "vec.i" = i)
      (loadNamed source target)
      (fun _ τ => Value target xs[i] τ)
      21 := by
  intro σ hσ
  obtain ⟨υ, hload, hresult⟩ :=
    Lax109476Proofs.RamArrayResult.load_spec
      B source xs i hi hB hiB hn hd σ hσ
  obtain ⟨τ, hsave, hvalue⟩ :=
    save_spec B target xs[i] hB hn hd hdisjoint υ hresult
  exact ⟨τ, by simpa [loadNamed] using hload.seq hsave, hvalue⟩

end FairDivision.Optimization.RamRationalArrayToScalar

namespace FairDivision.FE.Hardness
namespace HZPriceBlockScanRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds

/-- A canonical three-array load satisfies the minimum step's rational
register predicate. -/
theorem value_right_of_output (q : ℚ) (σ : Env)
    (h : RightOutput q σ) : Value "right" q σ := by
  change Lax109476Proofs.RamFractionInterface.RightValue q σ
  exact Lax109476Proofs.RamFractionInterface.rightValue_of_output q σ h

theorem value_left_of_output (q : ℚ) (σ : Env)
    (h : LeftOutput q σ) : Value "left" q σ := by
  change Lax109476Proofs.RamFractionInterface.LeftValue q σ
  exact Lax109476Proofs.RamFractionInterface.leftValue_of_output q σ h

end HZPriceBlockScanRAM
end FairDivision.FE.Hardness
