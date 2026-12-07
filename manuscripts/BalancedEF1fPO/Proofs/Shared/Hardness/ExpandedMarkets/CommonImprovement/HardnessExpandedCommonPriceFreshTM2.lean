import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedCommonPriceFreshResources
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Polytime
import Mathlib.Tactic

/-!
# Finite polynomial minimal-price and expenditure machine

A fixed machine reads the market and the two dual vectors, calculates
the exact zero-floored minimal supporting prices, scans every buyer's
expenditure and writes the resulting vector and maximum. Its polynomial
bounds include all rational arithmetic and source parsing.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CommonPriceFreshTM2

open CommonPriceFreshRAM CommonPriceFreshResources
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open Polynomial

def inputWords (a : Input) : List ℕ := CommonPriceInputRAM.words a

def instructions (a : Input) : ℕ :=
  programCost a.market.1.agents (readHeight (bitSize (inputWords a)))

theorem source_spec (a : Input) :
    Spec (base a)
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = answer a) (instructions a) := by
  rcases numeric a with ⟨hH, hHB, hLength, hWords, hPriceWidth, hArithmetic⟩
  intro σ hσ
  subst σ
  exact from_initEnv a (base a) (readHeight (bitSize (inputWords a)))
    hH hHB hLength hWords hPriceWidth hArithmetic

/-- No source-price or largest-expenditure oracle is a machine input. -/
theorem price_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a)) encode answer := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    inputWords id answer program extent exponentPolynomial instructionPolynomial instructions
  · intro a
    simp [exponentPolynomial]
  · exact source_spec
  · intro a u hu
    rcases numeric a with ⟨_, hHB, hLength, hWords, _⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLength
    · exact (hWords u hu).trans_lt hHB
  · exact cost_le

end CommonPriceFreshTM2
end FairDivision.FE.Hardness
