import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTDimensionGuardTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadValuationsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadScalarsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadWXiRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTReadPricePositiveRAM
import Lax109476Proofs.RamReadBody

/-!
# Uniform IMP+ reader for one FE padded-KKT query

This command is independent of `n` and `m`.  It reads the physical length
prefix and four header words, rejects oversized dimensions before multiplying
or entering a dependent loop, and reads every rational field into a distinct
reduced triple of arrays.  It ends with the imported trailing-input check.
The semantic and total cost theorem is staged in subsequent reader leaves.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTQueryReaderRAM

open Lax808846Proofs.Imp
open FairDivision.Optimization

def readPayload : Com :=
  .seq SpernerQPPaddedKKTReadValuationsRAM.readValuations
    (.seq SpernerQPPaddedKKTReadScalarsRAM.readScalars
      (.seq SpernerQPPaddedKKTReadWXiRAM.readWXi
        SpernerQPPaddedKKTReadPricePositiveRAM.readPricePositive))

/-- Leaves the unconsumed suffix untouched, as required by the framed reply parser. -/
def readQueryPrefix : Com :=
  .seq SpernerQPPaddedKKTReadHeaderRAM.readHeader
    (.seq SpernerQPPaddedKKTDimensionGuardRAM.checkDimensions
      (.ite (.eq (.var "input.valid") (.lit 1))
        readPayload .skip))

/-- Requires that the query occupy the entire input tape. -/
def readQuery : Com :=
  .seq readQueryPrefix Lax109476Proofs.RamReadBody.finishInput

end FairDivision.FE.SpernerQPPaddedKKTQueryReaderRAM
