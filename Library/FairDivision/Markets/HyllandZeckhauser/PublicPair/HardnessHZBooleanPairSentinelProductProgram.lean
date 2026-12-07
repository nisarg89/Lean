import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairProductProgram
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphTM2
import Lax218471Proofs.OutputBounds
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelSymbols
import Mathlib.Tactic

/-!
# Fixed graph product on a numeric-sentinel public pair

The public frame packer emits Boolean natural cells with a single
numeric `2` in between. The first `zero` symbol in that encoding lies
inside `encodeNat 2`. The fixed `splitSource` scan has copied the
preceding `separator` on each source stack. Three finite pop commands
remove the trailing `one` from input and both surplus separators;
then the existing source restoration, graph call, and final assembler
apply without a source- or answer-dependent command.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairSentinelProductProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Programs
open HZBooleanPairProductProgram

/-- Remove the final two symbols of `encodeNat 2` and both copied
leading separators after the unique-zero scan. -/
def trimSentinel : PairProgram :=
  .seq (.atom (.pop .input (fun _ _ => none)))
    (.seq (.atom (.pop .sourceReverse (fun _ _ => none)))
      (.atom (.pop .sourceCopyReverse (fun _ _ => none))))

/-- Source and answer are restored on the exact stacks required by the
existing total graph call. -/
def splitSentinelAndRestore : PairProgram :=
  .seq splitSource
    (.seq trimSentinel
      (.seq splitAnswer
        (.seq (reverseTransfer .sourceReverse .source)
          (reverseTransfer .sourceCopyReverse .sourceCopy))))

/-- One fixed graph call on the first public pair word; the second
public pair word is retained as an untouched answer segment. -/
def sourceGraphAnswerSentinelProduct : PairProgram :=
  .seq splitSentinelAndRestore
    (.seq (.call () .source) assembleTriple)

end HZBooleanPairSentinelProductProgram
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding LiteralBitEmitterRAM
open Lax218471.Subroutine Lax218471.PolynomialTime
open CircuitTotalGraphRAMExecution

/-- The single library relation is the graph of the already written
all-word finite TM2, on the exact source stack encoding. -/
def graphCallRelation :
    Unit → List Symbol → List Symbol → Prop :=
  fun _ => Graph
    (fun bits : List Bool => encode (bitWords bits))
    (fun graph : List ℕ => encode graph)
    totalGraphOutputWords

/-- The library implementation contains a fixed finite TM2 and its
polynomial time witness, rather than an arbitrary semantic oracle. -/
noncomputable def graphCallLibrary :
    ∀ i : Unit,
      Nonempty (Implementation (graphCallRelation i)) := by
  intro _
  exact ⟨Lax218471Proofs.OutputBounds.implementation
    CircuitTotalGraphTM2.allWordGraphTM2⟩

/-- The actual all-source graph routine has finite private alphabets. -/
noncomputable def graphCallFiniteLibrary :
    ∀ i : Unit, Nonempty (FairDivision.Optimization.FiniteTM2.FiniteImplementation
      (graphCallRelation i)) := by
  intro _
  exact CircuitTotalGraphTM2.allWordGraph_finitePolytime.graph_realizable

end FairDivision.FE.Hardness.HZBooleanPairProductProgram
