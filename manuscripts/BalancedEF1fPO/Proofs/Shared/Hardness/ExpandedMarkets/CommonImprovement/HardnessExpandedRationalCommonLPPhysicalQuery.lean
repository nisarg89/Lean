import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPEntryRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatProducerShell
import Mathlib.Tactic

/-!
# Complete physical exact common-gain LP request

The fixed classifier and one-entry proof feed the shared counted flat
array producer.  The generic Lax serializer then emits exactly the
common-gain LP input word consumed by the verified solver.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open ExactLPFlatProducer

/-- A single fixed command constructs the flat query and serializes it. -/
def commonLPPhysicalQuery : Com :=
  .seq (flatProducer commonLPFlatClassifierRAM
    "fe.common.lp")
    (writeProgramFromFlatArrayDynamic "fe.common.lp")

/-- The physical command writes the exact common-gain LP solver word
with a linear number of fixed-cost entry iterations. -/
theorem commonLPPhysicalQuery_spec {A H : ℕ}
    (w x : Fin A → Fin A → ℚ)
    (B : ℕ)
    (hWidth : CommonClassifierWidth A B)
    (hHeightB : queryHeight A H < B)
    (hCountB : entryCount A < B)
    (hH : 1 ≤ H)
    (hw : ∀ i g, Height (w i g) H)
    (hx : ∀ i g, Height (x i g) H) :
    Spec B
      (fun σ =>
        Represents "fe.common.lp"
          (List.replicate (entryCount A) 0) σ ∧
        CommonProducerContext w x σ)
      commonLPPhysicalQuery
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (program w x))
      ((419 + 4) * entryCount A + 6 +
        (35 * entryCount A + 12)) := by
  have hProgram := program_height w x hH hw hx
  have hlen : (flatProgramData (program w x)).length = entryCount A := by
    simp only [entryCount, flatProgramData_length]
  have hMargin : entryCount A + A * A + A + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hEntry : ∀ (current : List ℚ) (i : ℕ),
      RationalPrefixFilled
        (flatProgramData (program w x)) current i →
      ∀ (hi : i < (flatProgramData (program w x)).length),
      Spec B
        (fun σ => Represents "fe.common.lp" current σ ∧
          σ.vars "build.i" = i ∧
          σ.vars "build.count" =
            (flatProgramData (program w x)).length ∧
          CommonProducerContext w x σ)
        (entryBody commonLPFlatClassifierRAM
          "fe.common.lp")
        (fun _ τ => Represents "fe.common.lp"
          (current.set i
            ((flatProgramData (program w x)).get ⟨i, hi⟩)) τ ∧
          τ.vars "build.i" = i + 1 ∧
          τ.vars "build.count" =
            (flatProgramData (program w x)).length ∧
          CommonProducerContext w x τ)
        419 := by
    intro current i hPrefix hi
    simpa only [hlen, List.get_eq_getElem] using
      commonLPEntryBody_spec w x B hWidth hHeightB
        hCountB hH hw hx current i hPrefix hi
  have hShell := flatProduceAndWrite_of_entry_spec
    (program w x) B (queryHeight A H) 419
    "fe.common.lp" commonLPFlatClassifierRAM
    (CommonProducerContext w x)
    (by omega) hHeightB (by simpa only [hlen] using hCountB)
    hProgram
    (by
      intro σ h
      simpa only [CommonProducerContext, Represents, arrs_setVar, vars_setVar,
        String.reduceEq, ite_false] using h)
    (by
      intro σ h
      exact h.2.2.2.2.2.2.1)
    (by
      intro σ h
      exact h.2.2.2.2.2.2.2.1)
    (by
      intro σ h
      simpa only [hlen] using h.2.2.2.2.2.2.2.2)
    hEntry (by decide)
  simpa only [commonLPPhysicalQuery, hlen] using hShell

end RationalCommonLP
end FairDivision.FE.Hardness
