import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelPhysicalProgram
import Mathlib.Tactic

/-!
# Fixed dimension-prefixed two-sentinel postprocessor

The total graph producer already parses the two source dimensions on
accepted words. Its public product carries those two numeric values in
between the retained source and graph segments. On a rejected
source it supplies zero and zero. This fixed RAM program scans the source segment, reads those two
cells, then scans the graph segment to their numeric 2 markers,
then writes exactly the all-word HZ decoder's dimension-and-graph-length
payload. It does not repeat any source header or gate-table parse.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairDimensionPrefixPhysicalProgram

open Lax808846Proofs.Imp Lax109476Proofs.RamInput
open HZPublicPairTwoSentinelPhysicalProgram
open HZAnswerFrameCopyRAM

/-- The outer input length includes two dimension cells, a zero guard, and
two in-band sentinel cells. The unread suffix is precisely the HZ
answer word. -/
def writePrefixedAnswerSuffix : Com :=
  .seq (.assign "pack.count"
    (.sub (.sub (.sub (.var "input.remaining")
      (.var "segment.source.count"))
      (.var "segment.graph.count")) (.lit 5)))
    (.seq (.write (.var "pack.count"))
      copyAnswerPayload)

/-- All syntax is fixed. The two arrays are preallocated to the
physical numeric input length, independent of circuit dimensions. -/
def dimensionPrefixToHZPayload : Com :=
  .seq startInput
    (.seq (scanSegment "segment.source"
        "segment.source.count")
      (.seq (.read "circuit.n")
        (.seq (.read "graph.size")
          (.seq (.read "graph.guard")
            (.seq (scanSegment "segment.graph"
              "segment.graph.count")
            (.seq (.write (.var "circuit.n"))
              (.seq (.write (.var "graph.size"))
                (.seq (.write
                    (.var "segment.graph.count"))
                  (.seq replayGraph
                    writePrefixedAnswerSuffix)))))))))

end HZPublicPairDimensionPrefixPhysicalProgram
end FairDivision.FE.Hardness
