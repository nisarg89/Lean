import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFreshQueryResources
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Mathlib.Tactic

/-!
# Finite machine for the actual common-gain request

This machine starts with the serialized square market and allocation.
It emits the canonical request for the exact common-gain LP, including
all coefficients and baseline utilities. The dimension varies with the
input; every private alphabet of the constructed machine is finite.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonLPFreshQueryTM2

open CommonLPFreshQueryResources
open Lax808846Proofs.Imp Lax808846Proofs.Compile
open Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM
open Lax109476.RationalEncoding
open Lax218471.PolynomialTime
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Polynomial

def inputWords (a : Domain) : List ℕ := RationalMarketInputRAM.words a.1

def resultWords (a : Domain) : List ℕ :=
  encodeProgram (RationalCommonLP.program a.1.values a.1.allocation)

def instructions (a : Domain) : ℕ :=
  CommonLPFreshQueryRAM.programCost a.1.agents
    (readHeight (bitSize (inputWords a))) (readHeight (bitSize (inputWords a)))

theorem source_spec (a : Domain) :
    Spec (base a)
      (fun σ => σ = initEnv (CommonLPFreshQueryRAM.extent a.1.agents)
        ((inputWords a).length :: inputWords a))
      CommonLPFreshQueryRAM.program
      (fun _ τ => τ.out = resultWords a) (instructions a) := by
  rcases numeric a with ⟨hWidth, hB, hHB, hH, hLength, hWords,
    hw, hx, hArithmetic, hHeight, hCount⟩
  intro σ hσ
  subst σ
  exact CommonLPFreshQueryRAM.from_initEnv a.1 (base a)
    (readHeight (bitSize (inputWords a))) hWidth hB hHB hH hH
    hw hx hLength hWords hArithmetic hHeight hCount

/-- The actual caller length prefix is also bounded by the selected base. -/
theorem inputBound (a : Domain) :
    ∀ u ∈ (inputWords a).length :: inputWords a, u < base a := by
  rcases numeric a with ⟨_, _, hHB, _, hLength, hWords, _⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hLength
  · exact (hWords u hu).trans_lt hHB

/-- One finite polynomial computer handles every positive square
market, producing the literal LP request without a coefficient oracle. -/
theorem query_finiteTuringPolytime :
    FinitePolytime (fun a : Domain => encode (inputWords a)) encode resultWords := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    inputWords id resultWords CommonLPFreshQueryRAM.program
    (fun a => CommonLPFreshQueryRAM.extent a.1.agents)
    exponentPolynomial instructionPolynomial instructions
  · intro a
    simp only [exponentPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_ofNat]
    omega
  · exact source_spec
  · exact inputBound
  · exact cost_le

/-- Ordinary polynomial-time API for the same concrete query machine. -/
theorem query_turingPolytime :
    Polytime (fun a : Domain => encode (inputWords a)) encode resultWords :=
  query_finiteTuringPolytime.toPolytime

end CommonLPFreshQueryTM2
end FairDivision.FE.Hardness
