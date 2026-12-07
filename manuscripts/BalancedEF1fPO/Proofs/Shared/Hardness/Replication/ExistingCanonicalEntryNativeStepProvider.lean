import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryStepParent
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryHeight
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZUniformPriceStepRAM

/-!
# Exact native single-entry parser provider

This supplies the two smaller step boundaries from the existing native
accepted/rejected theorems, specialized to the one allocated price cell.
The same native command and its syntactic count frame are used. The resulting
entryChildren runs the existing initialization, one native while iteration,
and the existing rational writer through the checked compiler adapter.

No field below assumes all-word normalization or its FP result. Actual native
step proofs and their imported parser/normalizer proofs must pass before this
provider can be reported as closed. A missing import is a preflight gate.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalEntryNativeStepProvider

open FairDivision.FE FairDivision.FE.Hardness
open HZUniformPriceRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays

/-- The actual native command supplies both smaller conditional children. -/
def stepChildren : ExistingCanonicalEntryStepParent.Children where
  step := uniformHZPriceEntryStep
  count_not_written := by decide
  accepted := by
    intro B symbols tail hB hEntry hTracks
    have h := uniformHZPriceEntryStep_accepted B 0 [0] symbols tail
      (by simp) (by omega) hB hEntry hTracks
    simpa only [List.set_cons_zero, Nat.zero_add] using h
  rejected := by
    intro B bits hPower hOne hReject
    intro σ hPre
    obtain ⟨τ, hRun, _, hIndex, _, hInput, hRemaining, hValid, hOut⟩ :=
      uniformHZPriceEntryStep_rejected B 0 1 [0] bits hPower hOne hReject σ hPre
    exact ⟨τ, hRun, ⟨hInput, hRemaining, hValid⟩, hIndex, hOut⟩

/-- Actual while specialization plus the pure exact decoded-height provider. -/
def runChildren : ExistingCanonicalEntryRunParent.Children :=
  ExistingCanonicalOneEntryParserParent.runChildren
    (ExistingCanonicalEntryStepParent.oneEntryChildren stepChildren)
    ExistingCanonicalEntryHeight.decoded_height

/-- Actual initialized parser/writer computer supplies the existing validator
interface, without importing the general multi-price traversal. -/
noncomputable def entryChildren : ExistingCanonicalEntryParent.Children :=
  ExistingCanonicalEntryRunParent.entryChildren runChildren

end FEBlueprint.ExistingCanonicalEntryNativeStepProvider

#print axioms FEBlueprint.ExistingCanonicalEntryNativeStepProvider.stepChildren
#print axioms FEBlueprint.ExistingCanonicalEntryNativeStepProvider.runChildren
#print axioms FEBlueprint.ExistingCanonicalEntryNativeStepProvider.entryChildren
