import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDimensionHeaderCoreRAM

/-! The original fixed canonical two-dimension command, separate from its square-market specialization. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedCanonicalSourceHeadersRAM

open Lax808846Proofs.Imp
open FairDivision.FE.SpernerRawGridLengthFieldRAM

/-- Read the RAM length cell and the two canonical dimension fields. -/
def readCanonicalSquareHeaders : Com :=
  .seq (.read "raw.bodyLength")
    (.seq readRawLengthField
      (.seq (.assign "fe.n" (.var "raw.instance.length"))
        (.seq readRawLengthField
          (.assign "fe.m" (.var "raw.instance.length")))))

end FairDivision.FE.Hardness.ExpandedCanonicalSourceHeadersRAM
