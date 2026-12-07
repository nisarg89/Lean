import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPHeight
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Mathlib.Tactic

/-!
# Costed exact common-gain LP tape writer

Once its flat rational array is populated, the shared fixed Lax writer
emits the exact common-gain LP query word.  The height premise is
derived from the copied valuation and allocation input coordinates.
The separate flat-array population command remains to be composed.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamRationalArrays
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization

/-- Number of rational datums in the exact common-gain query. -/
def entryCount (A : ℕ) : ℕ :=
  let r := Fintype.card (CommonLPRow A)
  let s := Fintype.card (CommonLPVar A)
  r * s + r + s

/-- One fixed writer using the shared Lax rational serialization. -/
def commonLPQueryWriter : Com :=
  writeProgramFromFlatArrayDynamic "fe.common.lp"

/-- The populated flat array is serialized exactly into the solver's
input format, with an explicit linear operation count. -/
theorem commonLPQueryWriter_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (B : ℕ)
    (hB : 1 < B)
    (hHB : queryHeight A H < B)
    (hCount : entryCount A < B)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H) :
    Spec B
      (fun σ =>
        Represents "fe.common.lp"
          (flatProgramData (program w x)) σ ∧
        σ.vars "fe.rows" = Fintype.card (CommonLPRow A) ∧
        σ.vars "fe.split" = Fintype.card (CommonLPVar A) ∧
        σ.vars "build.count" = entryCount A)
      commonLPQueryWriter
      (fun σ τ =>
        τ.out = σ.out ++
          Lax109476.RationalEncoding.encodeProgram
            (program w x))
      (35 * entryCount A + 12) := by
  have hheight := program_height w x hH hw hx
  have hwriter := writeProgramFromFlatArrayDynamic_spec
    (program w x) B (queryHeight A H) "fe.common.lp"
    hB hHB (by simpa [entryCount] using hCount)
    hheight
  simpa [commonLPQueryWriter, entryCount] using hwriter

end RationalCommonLP
end FairDivision.FE.Hardness
