import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualCommonDualTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedCommonPriceFreshTM2
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport

/-!
# Actual common-gain dual, minimal prices and expenditure maximum

This composes the exact common-gain call with the initialized physical
arithmetic stage. The welfare weights and potentials on the second
stage's input are precisely the vectors parsed from the first stage's
actual solver reply. The final encoded result retains both original
matrices and the actual calculated prices and normalization denominator.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ActualCommonPricesTM2

open Lax109476.RationalEncoding
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open ActualCommonDualTM2

noncomputable def priceInput (a : ActualCommonDualTM2.Input) : CommonPriceInputRAM.Input :=
  ⟨a.market, RationalCommonLP.weight (actualReply a).dual,
    RationalCommonLP.potential (actualReply a).dual⟩

noncomputable def prices (a : ActualCommonDualTM2.Input) : Fin a.market.1.agents → ℚ :=
  CommonPriceFreshRAM.prices (priceInput a)

noncomputable def maximumSpending (a : ActualCommonDualTM2.Input) : ℚ :=
  CommonPriceFreshRAM.maximumSpending (priceInput a)

noncomputable def answerWords (a : ActualCommonDualTM2.Input) : List ℕ :=
  CommonPriceFreshRAM.answer (priceInput a)

theorem priceInput_words (a : ActualCommonDualTM2.Input) :
    CommonPriceInputRAM.words (priceInput a) = ActualCommonDualTM2.answerWords a := rfl

/-- This includes physical query construction, the actual exact LP
solver, exact dual reading, all adjusted scores, minimal-price maxima,
and the largest-expenditure scan. -/
theorem actual_prices_finiteTuringPolytime :
    FinitePolytime (fun a : ActualCommonDualTM2.Input => encode (ActualCommonDualTM2.inputWords a))
      encode answerWords := by
  have hDual : FinitePolytime
      (fun a : ActualCommonDualTM2.Input => encode (ActualCommonDualTM2.inputWords a))
      (fun a : CommonPriceInputRAM.Input => encode (CommonPriceFreshTM2.inputWords a))
      priceInput :=
    finiteChangeOutput ActualCommonDualTM2.actual_dual_finiteTuringPolytime (fun _ => rfl)
  change FinitePolytime
    (fun a : ActualCommonDualTM2.Input => encode (ActualCommonDualTM2.inputWords a))
    encode (fun a : ActualCommonDualTM2.Input => CommonPriceFreshRAM.answer (priceInput a))
  exact hDual.comp CommonPriceFreshTM2.price_finiteTuringPolytime

/-- These are the exact values used in the deterministic mathematical
source-recovery function. -/
theorem computed_data (a : ActualCommonDualTM2.Input) :
    RationalCommonLP.actualCommonDual? a.market.1.values a.market.1.allocation =
        some (actualReply a).dual ∧
    prices a = RationalCommonLP.minimalPriceRat a.market.2 a.market.1.values
      (RationalCommonLP.weight (actualReply a).dual)
      (RationalCommonLP.potential (actualReply a).dual) ∧
    maximumSpending a = MaximumSpendingRAM.maximumSpendingRat (prices a) a.market.1.allocation :=
  ⟨ActualCommonDualTM2.actualCommonDual_eq a, rfl, rfl⟩

theorem answerWords_eq (a : ActualCommonDualTM2.Input) :
    answerWords a = ActualCommonDualTM2.inputWords a ++
      encodeVector (prices a) ++ encodeRational (maximumSpending a) := rfl

end ActualCommonPricesTM2
end FairDivision.FE.Hardness
