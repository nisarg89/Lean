import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedActualRecoveryCallTM2
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryFeasibleOfAnswer
import ArithmeticPrograms.Machines.LaxFiniteSubstitution
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Mathlib.Tactic

/-!
# The actual two-call source recovery in polynomial bit time

The domain property is the success conclusion already proved by the
manuscript's rational recovery argument. It carries no runtime data.
The first physical call obtains its actual completed allocation; this
literal allocation becomes the second physical call's source matrix.
Both query preparation and certificate parsing are included.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ActualTwoLPRecoveryTM2

open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open ActualRecoveryCallTM2

/-- Replace only the matrix currently being completed or corrected. -/
def withAllocation (a : Data) (Y : Fin a.1.market.1.agents → Fin a.1.market.1.agents → ℚ) : Data :=
  ⟨{ market := ⟨{ a.1.market.1 with allocation := Y }, a.1.market.2⟩,
      alpha := a.1.alpha, xi := a.1.xi }, a.2⟩

/-- A mathematical source guarantee, erased from the actual input tape. -/
def Succeeds (a : Data) : Prop :=
  ∃ F Z : Fin a.1.market.1.agents → Fin a.1.market.1.agents → ℚ,
    SourceColumnLP.solveColumn? (sourceAllowedBool a.1.market.1.values a.1.alpha)
      a.1.market.1.allocation a.1.alpha (RecoveryDataPortsRAM.capValue a.1) = some F ∧
    SupportCorrectionLP.solveCorrection? (sourceAllowedBool a.1.market.1.values a.1.alpha)
      F (SupportCorrectionLP.correctionBudget F) = some Z

def Input := {a : Data // Succeeds a}

private theorem first_feasible (a : Input) :
    ∃ z, Lax109476.LinearProgram.PrimalFeasible (ActualRecoveryCallTM2.lp .column a.1) z := by
  obtain ⟨F, Z, hColumn, _⟩ := a.2
  exact RecoveryFeasibleOfAnswer.column _ _ _ _ F hColumn

def firstCall (a : Input) : ActualRecoveryCallTM2.Input .column := ⟨a.1, first_feasible a⟩

private theorem first_output_eq (a : Input)
    (F : Fin a.1.1.market.1.agents → Fin a.1.1.market.1.agents → ℚ)
    (hF : SourceColumnLP.solveColumn? (sourceAllowedBool a.1.1.market.1.values a.1.1.alpha)
      a.1.1.market.1.allocation a.1.1.alpha (RecoveryDataPortsRAM.capValue a.1.1) = some F) :
    outputData (firstCall a) = withAllocation a.1 F := by
  have hMatrix : (outputData (firstCall a)).1.market.1.allocation = F :=
    Option.some.inj ((solveColumn_eq (firstCall a)).symm.trans hF)
  have hRecord : outputData (firstCall a) =
      withAllocation a.1 (outputData (firstCall a)).1.market.1.allocation := rfl
  rw [hMatrix] at hRecord
  exact hRecord

private theorem second_feasible (a : Input) :
    ∃ z, Lax109476.LinearProgram.PrimalFeasible
      (ActualRecoveryCallTM2.lp .correction (outputData (firstCall a))) z := by
  obtain ⟨F, Z, hColumn, hCorrection⟩ := a.2
  have hFeasible := RecoveryFeasibleOfAnswer.correction _ F _ Z hCorrection
  rw [first_output_eq a F hColumn]
  exact hFeasible

noncomputable def secondCall (a : Input) : ActualRecoveryCallTM2.Input .correction :=
  ⟨outputData (firstCall a), second_feasible a⟩

noncomputable def result (a : Input) : Data := outputData (secondCall a)

def inputWords (a : Input) : List ℕ := CommonPriceInputRAM.words a.1.1

noncomputable def answerWords (a : Input) : List ℕ := CommonPriceInputRAM.words (result a).1

/-- One concrete finite polynomial computer executes both actual calls.
The second call's primal input is precisely the first call's output. -/
theorem recovery_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a))
      (fun a : Data => encode (CommonPriceInputRAM.words a.1)) result := by
  have hFirst := finiteReindex (call_data_finiteTuringPolytime .column) firstCall
  have hTyped : FinitePolytime (fun a : Input => encode (inputWords a))
      (fun a : ActualRecoveryCallTM2.Input .correction => encode (ActualRecoveryCallTM2.inputWords a))
      secondCall :=
    finiteChangeOutput hFirst (fun _ => rfl)
  exact hTyped.comp (call_data_finiteTuringPolytime .correction)

/-- The output matrices are the same particular matrices used by the
actual deterministic source-recovery decoder. -/
theorem actual_replies (a : Input) :
    let F := (outputData (firstCall a)).1.market.1.allocation
    let Z := (result a).1.market.1.allocation
    SourceColumnLP.solveColumn? (sourceAllowedBool a.1.1.market.1.values a.1.1.alpha)
      a.1.1.market.1.allocation a.1.1.alpha (RecoveryDataPortsRAM.capValue a.1.1) = some F ∧
    SupportCorrectionLP.solveCorrection? (sourceAllowedBool a.1.1.market.1.values a.1.1.alpha)
      F (SupportCorrectionLP.correctionBudget F) = some Z := by
  refine ⟨solveColumn_eq (firstCall a), ?_⟩
  simpa only [secondCall, firstCall, result, outputData, parserInput,
    RecoveryPrimalFrameRAM.updated] using solveCorrection_eq (secondCall a)

/-- Every other source datum is retained literally across both calls. -/
theorem result_context (a : Input) :
    (result a).1.market.1.values = a.1.1.market.1.values ∧
    (result a).1.alpha = a.1.1.alpha ∧ (result a).1.xi = a.1.1.xi := ⟨rfl, rfl, rfl⟩

/-- A convenient word-output API for the same finite machine. -/
theorem answer_finiteTuringPolytime :
    FinitePolytime (fun a : Input => encode (inputWords a)) encode answerWords :=
  finiteChangeOutput recovery_finiteTuringPolytime (fun _ => rfl)

end ActualTwoLPRecoveryTM2
end FairDivision.FE.Hardness
