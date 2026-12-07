import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerFrameCopyRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackUpdateRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackFinishRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Fixed RAM program from two numeric sentinels to the HZ input tape

The physical input is the ordinary numeric word
`source bits ++ [2] ++ graph bits ++ [2] ++ answer bits`, with an outer
length cell supplied by the pinned TM2 word adapter. Two bounded scans
collect the Boolean source and graph segments into zeroed arrays.
The source's first two self-delimiting natural headers are decoded from
its array; no gate-table parse is needed after the total graph producer.
The program then writes source-wire count, gadget vertex count, graph
length, graph bits, answer length, and answer bits in exactly the order
read by the all-word HZ decoder. All command syntax is fixed.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTwoSentinelPhysicalProgram

open Lax808846Proofs.Imp
open Lax109476Proofs.RamInput
open HZAnswerFrameCopyRAM

/-- One actual input read. The public pair image has both sentinel
cells, so neither fixed scan reaches the end of its tape. -/
def readSentinelCell : Com :=
  .read "segment.cell"

/-- One Boolean segment is stored in a preallocated zeroed array. Its
count and the unread suffix are retained when the numeric 2 is read. -/
def scanSegment (array count : String) : Com :=
  .seq (.assign count (.lit 0))
    (.seq readSentinelCell
      (.while (.lt (.var "segment.cell") (.lit 2))
        (.seq (.store array (.var count)
          (.var "segment.cell"))
          (.seq (.assign count
            (.add (.var count) (.lit 1)))
            readSentinelCell))))

/-- Read the source array at the current position without leaving its
physical allocation. Exhaustion is represented by cell 2 and a failed
header flag, so the unary loop cannot run forever. -/
def readSourceArrayCell : Com :=
  .ite (.lt (.var "header.pos")
      (.var "segment.source.count"))
    (.seq (.assign "header.cell"
      (.get "segment.source" (.var "header.pos")))
      (.assign "header.pos"
        (.add (.var "header.pos") (.lit 1))))
    (.seq (.assign "header.valid" (.lit 0))
      (.assign "header.cell" (.lit 2)))

/-- The unary length prefix is a run of ones followed by zero.
`header.mode = 0` means still scanning; 1 means terminated; 2 means
malformed or exhausted. -/
def readArrayUnarySize : Com :=
  .seq (.assign "header.size" (.lit 0))
    (.seq (.assign "header.mode" (.lit 0))
      (.while (.eq (.var "header.mode") (.lit 0))
        (.seq readSourceArrayCell
          (.ite (.eq (.var "header.cell") (.lit 1))
            (.assign "header.size"
              (.add (.var "header.size") (.lit 1)))
            (.ite (.eq (.var "header.cell") (.lit 0))
              (.assign "header.mode" (.lit 1))
              (.assign "header.mode" (.lit 2)))))))

/-- The binary body uses the already proven forward binary track
update and finalizer. Its running place doubles after each bit and
Mathlib's noncanonical trailing-zero correction is preserved. -/
def readArrayBinaryBody : Com :=
  .seq (.assign "header.i" (.lit 0))
    (.seq (.assign "header.value" (.lit 0))
      (.seq (.assign "header.place" (.lit 1))
        (.seq (.assign "header.lastZero" (.lit 0))
          (.seq (.assign "header.seen" (.lit 0))
            (.seq
              (.while (.lt (.var "header.i")
                  (.var "header.size"))
                (.seq readSourceArrayCell
                  (.seq (.assign "entry.bit"
                    (.var "header.cell"))
                    (.seq (HZBinaryTrackUpdateRAM.updateTrack
                        "header")
                      (.assign "header.i"
                        (.add (.var "header.i") (.lit 1)))))))
              (HZBinaryTrackFinishRAM.finishTrack "header"))))))

/-- Read one complete length-prefixed natural from the retained source
array, setting `header.valid = 0` on an invalid or short record. -/
def readArrayNatHeader : Com :=
  .seq readArrayUnarySize
    (.ite (.eq (.var "header.mode") (.lit 1))
      readArrayBinaryBody
      (.assign "header.valid" (.lit 0)))

/-- The only source information required after the graph product is
the two initial dimensions. The source circuit's gate table is already
validated on the nonempty-graph branch. -/
def readSourceDimensions : Com :=
  .seq (.assign "header.pos" (.lit 0))
    (.seq (.assign "header.valid" (.lit 1))
      (.seq readArrayNatHeader
        (.seq (.assign "circuit.n" (.var "header.decoded"))
          (.seq readArrayNatHeader
            (.assign "gate.count" (.var "header.decoded"))))))

/-- Dimensions default to zero for the empty-graph branch, regardless
of whether a rejected source had a syntactically readable prefix. -/
def selectOutputDimensions : Com :=
  .ite (.eq (.var "segment.graph.count") (.lit 0))
    (.seq (.assign "circuit.n" (.lit 0))
      (.assign "graph.size" (.lit 0)))
    (.ite (.eq (.var "header.valid") (.lit 1))
      (.assign "graph.size"
        (.add (.var "circuit.n")
          (.mul (.lit 4) (.var "gate.count"))))
      (.seq (.assign "circuit.n" (.lit 0))
        (.assign "graph.size" (.lit 0))))

/-- Re-emit graph bits from the counted array after writing the graph
length cell. -/
def replayGraphBit : Com :=
  .seq (.write (.get "segment.graph"
      (.var "segment.graph.i")))
    (.assign "segment.graph.i"
      (.add (.var "segment.graph.i") (.lit 1)))

def replayGraph : Com :=
  .seq (.assign "segment.graph.i" (.lit 0))
    (.while (.lt (.var "segment.graph.i")
      (.var "segment.graph.count")) replayGraphBit)

/-- The unread suffix after the second sentinel is exactly the HZ
answer bit word. The answer length is the outer input length less the
two measured segment lengths and two sentinel cells. -/
def writeFramedAnswerSuffix : Com :=
  .seq (.assign "pack.count"
    (.sub (.sub (.sub (.var "input.remaining")
      (.var "segment.source.count"))
      (.var "segment.graph.count")) (.lit 2)))
    (.seq (.write (.var "pack.count"))
      copyAnswerPayload)

/-- Rejected source words give an empty graph segment. Avoid reading
its arbitrary source header at all in that branch. The accepted branch
has two canonical dimension headers by the total graph producer. -/
def prepareDimensions : Com :=
  .ite (.eq (.var "segment.graph.count") (.lit 0))
    (.seq (.assign "circuit.n" (.lit 0))
      (.assign "graph.size" (.lit 0)))
    (.seq readSourceDimensions selectOutputDimensions)

/-- The complete fixed postproduct machine. The two input-sized arrays
`segment.source` and `segment.graph` are initially zeroed by the RAM
simulation environment. -/
def twoSentinelToDimensionPayload : Com :=
  .seq startInput
    (.seq (scanSegment "segment.source"
        "segment.source.count")
      (.seq (scanSegment "segment.graph"
          "segment.graph.count")
        (.seq prepareDimensions
          (.seq (.write (.var "circuit.n"))
              (.seq (.write (.var "graph.size"))
                (.seq (.write
                    (.var "segment.graph.count"))
                  (.seq replayGraph
                    writeFramedAnswerSuffix)))))))

end HZPublicPairTwoSentinelPhysicalProgram
end FairDivision.FE.Hardness
