import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionFreshResources
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Mathlib.Tactic

/-!
# Actual finite polynomial copied-allocation projection machine

The output is precisely the shared recovery-input format: original source
utilities, retained source mass, actual normalized cutoff source prices,
and the calculated column cap in the first metadata coordinate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ProjectionFreshTM2

open ProjectionFreshInputRAM ProjectionFreshResources
open FairDivision.Optimization.FiniteTM2
open Lax759944.BinaryWordEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Polynomial

def instructions (a : Input) := ProjectionFreshRAM.programCost a (readHeight (bitSize (words a)))

theorem source_spec (a : Input) :
    Spec (base a) (fun σ => σ = initEnv (extent a) ((words a).length :: words a))
      ProjectionFreshRAM.program (fun _ τ => τ.out = CommonPriceInputRAM.words (result a)) (instructions a) := by
  rcases numeric a with ⟨hH, hHB, hHeader, hLength, hWords, hDim, hSourceDim,
    hCount, hT, hPriceDim, hMultiply, hCompare, hSum, hProduct, hWriter, hConstant⟩
  exact ProjectionFreshRAM.from_initEnv a (base a) (readHeight (bitSize (words a)))
    hH hHB hHeader hLength hWords hDim hSourceDim hCount hT hPriceDim
    hMultiply hCompare hSum hProduct hWriter hConstant

/-- Complete literal-record producer, including every input loader,
cutoff comparison, allowed-edge test, exact projection sum, reciprocal,
metadata coordinate and output word. -/
theorem projection_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (words a))
      (fun a : CommonPriceInputRAM.Input => encode (CommonPriceInputRAM.words a)) result := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec words
    CommonPriceInputRAM.words result ProjectionFreshRAM.program extent
    exponentPolynomial instructionPolynomial instructions
  · intro a
    simp [exponentPolynomial]
  · exact source_spec
  · intro a u hu
    rcases numeric a with ⟨_, hHB, _, hLength, hWords, _⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLength
    · exact (hWords u hu).trans_lt hHB
  · exact cost_le

/-- The cap read by the following two actual recovery calls is exactly
144d. No supplied cap or normalized source prices occur on the input. -/
theorem output_fields (a : Input) :
    (result a).market.1.values = a.u ∧
    (result a).market.1.allocation =
      expandedRetainedSourceMassRat (d := a.d) a.u
        (SourceCutoffPriceVectorRAM.sourcePrices (d := a.d) a.p a.bmax a.rho
          ⟨0, a.copiesPositive⟩) a.x ∧
    (result a).alpha = SourceCutoffPriceVectorRAM.sourcePrices (d := a.d)
      a.p a.bmax a.rho ⟨0, a.copiesPositive⟩ ∧
    RecoveryDataPortsRAM.capValue (result a) = 144 * a.d := by
  exact ⟨rfl, rfl, rfl, result_cap a⟩

end FairDivision.FE.Hardness.ProjectionFreshTM2
