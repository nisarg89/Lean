import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridLengthFieldRAM

/-! Fixed dimension-header command and its original scalar cost, shared independently of Kuhn point queries. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridDimensionHeadersRAM

open Lax808846Proofs.Imp
open FairDivision.FE.SpernerRawGridLengthFieldRAM

/-- Preserve the outer frame length while reusing its reader for the
internal dimensions. -/
def readThreeRawHeaders : Com :=
  .seq readRawLengthField
    (.seq (.assign "raw.bodyLength" (.var "raw.instance.length"))
      (.seq readRawLengthField
        (.seq (.assign "fe.n" (.var "raw.instance.length"))
          (.seq readRawLengthField
            (.assign "fe.m" (.var "raw.instance.length"))))))

def headerCost (k : ℕ) : ℕ :=
  ((9 * (Nat.size k + 1) + 8) +
    (25 * Nat.size k + 22) + 2)

end FairDivision.FE.SpernerRawGridDimensionHeadersRAM
