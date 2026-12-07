import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualRecoveryData
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedProjectionFreshTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedRecoveredHZAnswerTM2
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-!
# Actual projected recovery through the final public Boolean answer

This computer starts with the literal projection input: source utilities,
the actual expanded fractional allocation, minimal prices, maximum
expenditure and cutoff. It computes the normalized source prices and
retained source allocation, performs both actual recovery LP calls,
and emits the final public rational HZ answer bits.

The success property is proof-only and is supplied for every accepted
copied-market output by the fixed-scale manuscript argument.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ActualProjectedRecoveryTM2

open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport

abbrev Input := ActualExpandedRecoveryData.SuccessfulInput

noncomputable def projectionInput (a : Input) := ActualExpandedRecoveryData.projection a.1
noncomputable def inputWords (a : Input) := ProjectionFreshInputRAM.words (projectionInput a)
noncomputable def recoveryInput (a : Input) := ActualExpandedRecoveryData.recoveryInput a
noncomputable def result (a : Input) := ActualTwoLPRecoveryTM2.result (recoveryInput a)
noncomputable def answerBits (a : Input) := RecoveredHZAnswerRAM.answer (result a).1

/-- All projected data are calculated by the physical fresh loader,
cutoff-price scan and retained-mass sum. -/
theorem prepared_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a))
      (fun a : ActualTwoLPRecoveryTM2.Input => encode (ActualTwoLPRecoveryTM2.inputWords a))
      recoveryInput := by
  have h := finiteReindex ProjectionFreshTM2.projection_finiteTuringPolytime projectionInput
  exact finiteChangeOutput h (fun _ => rfl)

/-- The complete two-call stage returns its actual final matrix record. -/
theorem recovery_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a))
      (fun a : ActualRecoveryCallTM2.Data => encode (CommonPriceInputRAM.words a.1)) result := by
  exact prepared_finiteTuringPolytime.comp ActualTwoLPRecoveryTM2.recovery_finiteTuringPolytime

/-- Projection, two actual LP calls and the literal public Boolean codec
in one finite-alphabet polynomial-time machine. -/
theorem answer_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a))
      (id : List Bool → List Bool) answerBits := by
  have hRecord : FinitePolytime (fun a : Input => encode (inputWords a))
      (fun a : CommonPriceInputRAM.Input => encode (CommonPriceInputRAM.words a))
      (fun a => (result a).1) :=
    finiteChangeOutput recovery_finiteTuringPolytime (fun _ => rfl)
  exact FairDivision.Optimization.TM2HeterogeneousComposition.finite_comp hRecord
    RecoveredHZAnswerTM2.answer_finiteTuringPolytime

end FairDivision.FE.Hardness.ActualProjectedRecoveryTM2
