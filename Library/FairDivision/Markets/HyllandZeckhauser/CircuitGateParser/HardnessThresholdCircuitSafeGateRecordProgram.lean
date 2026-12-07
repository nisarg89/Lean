import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTagTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeWireIndexRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateScheduleRAM

/-!
# Fixed guarded gate-record command

Every bounded wire field is read with the total natural reader. A
failed tag or wire field skips the remaining record, leaving
`input.valid = 0` for the outer gate-table loop. The three public tag
kinds select two or three wire fields as in the source codec. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateRecordProgram

open Lax808846Proofs.Imp
open CircuitSafeGateTagRAM CircuitSafeWireIndexRAM

/-- Parse and store two bounded wire indices. -/
def readSafeTwoWireFields : Com :=
  .seq readSafeWireIndex
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq
        (.assign "gate.u"
          (.var "graph.header.decoded"))
        (.seq readSafeWireIndex
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.v"
              (.var "graph.header.decoded"))
            .skip)))
      .skip)

/-- Parse and store three bounded wire indices. -/
def readSafeThreeWireFields : Com :=
  .seq readSafeTwoWireFields
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq readSafeWireIndex
        (.ite (.eq (.var "input.valid")
            (.lit 1))
          (.assign "gate.w"
            (.var "graph.header.decoded"))
          .skip))
      .skip)

/-- Parse one source record after the early size guard. An invalid
tag or wire field makes the outer table loop reject this record. -/
def readSafeGateRecord : Com :=
  .seq readSafeGateTag
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.ite (.eq (.var "gate.kind") (.lit 0))
        readSafeTwoWireFields
        readSafeThreeWireFields)
      .skip)

/-- One counted gate iteration. A failed record jumps the cursor to
the declared end, so the fixed loop cannot read further malformed
records. -/
def safeGateLoopBody : Com :=
  .seq readSafeGateRecord
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.assign "gate.g"
        (.add (.var "gate.g") (.lit 1)))
      (.assign "gate.g"
        (.var "gate.count")))

/-- Read exactly the advertised number of records if they are valid;
otherwise stop at the first rejected record. -/
def readSafeAllGateRecords : Com :=
  .seq (.assign "gate.g" (.lit 0))
    (.while (.lt (.var "gate.g")
      (.var "gate.count"))
      safeGateLoopBody)

end CircuitSafeGateRecordProgram
end FairDivision.FE.Hardness
