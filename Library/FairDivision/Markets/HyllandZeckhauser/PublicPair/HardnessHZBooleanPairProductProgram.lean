import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSymbolDelimiter
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphTM2
import Lax218471Proofs.Substitution
import Lax218471Proofs.OutputBounds
import Mathlib.Tactic

/-!
# Fixed finite stack program for graphing the first paired word

The source and HZ answer are separated by the spare `Symbol.zero` cell.
The program duplicates the source onto two private stacks, retains the
answer on another stack, invokes the one existing total graph TM2 on
one source copy, and assembles a three-segment result. Its syntax is
independent of all source and answer lengths and of the circuit gates.
The operational and polynomial-time proof is in the following module.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairProductProgram

open Lax759944.BinaryWordEncoding
open Lax218471.Programs
open HZBooleanPairSymbolDelimiter

/-- All tapes of the paired product have the same pinned finite
three-symbol alphabet. -/
inductive Port
  | input
  | sourceReverse
  | source
  | sourceCopyReverse
  | sourceCopy
  | answerReverse
  | answer
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.input, .sourceReverse, .source, .sourceCopyReverse, .sourceCopy, .answerReverse, .answer,
      .scratch, .output}, by intro port; cases port <;> simp⟩

/-- The current symbol is the only finite control needed by the
splitter and each counted-by-emptiness transfer. -/
abbrev Control := Option Symbol

abbrev PairProgram :=
  Program Port Symbol Control Unit

/-- Copy all cells from one stack to another, reversing their order.
The loop guard reads one finite-control bit, not an input-dependent
program counter. -/
def reverseTransfer (src dst : Port) : PairProgram :=
  .seq (.atom (.peek src (fun _ x => x)))
    (.loop Option.isSome
      (.seq (.atom (.pop src (fun _ x => x)))
        (.seq (.atom (.push dst
          (fun st => st.getD .separator)))
          (.atom (.peek src (fun _ x => x))))))

/-- The first spare zero is a source/answer separator. Every source
encoding cell is copied twice for the later graph call and dimension
header extraction. -/
def splitSourceStep : PairProgram :=
  .seq (.atom (.pop .input (fun _ x => x)))
    (.seq (.atom (.push .sourceReverse
      (fun st => st.getD .separator)))
      (.seq (.atom (.push .sourceCopyReverse
        (fun st => st.getD .separator)))
        (.atom (.peek .input (fun _ x => x)))))

def splitSource : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x)))
    (.seq (.loop (fun st => st != some .zero)
      splitSourceStep)
      (.atom (.pop .input (fun _ _ => none))))

/-- The remaining input cells form the full encoded HZ answer word. -/
def splitAnswerStep : PairProgram :=
  .seq (.atom (.pop .input (fun _ x => x)))
    (.seq (.atom (.push .answerReverse
      (fun st => st.getD .separator)))
      (.atom (.peek .input (fun _ x => x))))

def splitAnswer : PairProgram :=
  .seq (.atom (.peek .input (fun _ x => x)))
    (.loop Option.isSome splitAnswerStep)

/-- Source and answer are stored on separate stacks before the graph
subroutine is called. The source copy survives the call. -/
def splitAndRestore : PairProgram :=
  .seq splitSource
    (.seq splitAnswer
      (.seq (reverseTransfer .sourceReverse .source)
        (reverseTransfer .sourceCopyReverse .sourceCopy)))

/-- Reverse each output segment into one scratch stack, then reverse
the entire scratch stack to restore the source/graph/answer order.
The zero cells are unique segment delimiters. -/
def assembleTriple : PairProgram :=
  .seq (reverseTransfer .sourceCopy .scratch)
    (.seq (.atom (.push .scratch (fun _ => .zero)))
      (.seq (reverseTransfer .source .scratch)
        (.seq (.atom (.push .scratch (fun _ => .zero)))
          (.seq (reverseTransfer .answerReverse .answer)
            (.seq (reverseTransfer .answer .scratch)
              (reverseTransfer .scratch .output))))))

/-- One graph-subroutine call is the only nontrivial computation. The
source and answer split/assembly code is fixed and explicit. -/
def sourceGraphAnswerProduct : PairProgram :=
  .seq splitAndRestore
    (.seq (.call () .source) assembleTriple)

end HZBooleanPairProductProgram
end FairDivision.FE.Hardness
