import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawMaskAllocation
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryConditionalRAM
import Mathlib.Tactic

/-!
# Initial FE query arrays for every physical word list

The total parser needs arrays sized from the two physical header words even
when those words do not describe a valid query.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawAllExtents

open Lax808846Proofs.Imp
open Lax109476Proofs.RamEllipsoidStep
open FairDivision.FE

theorem raw_extents (xs tape : List ℕ) :
    SpernerQPPaddedKKTRawPayloadTotalRAM.RawExtents
      (xs.headD 0) (xs.tail.headD 0)
      (initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs) tape) := by
  let q : SpernerQPPaddedKKTQuery :=
    ⟨xs.headD 0,xs.tail.headD 0,0,0,0,0,0,⟨0,0,0⟩,0,0⟩
  exact SpernerQPPaddedKKTRamAllocation.query_extents q tape

end FairDivision.FE.SpernerQPPaddedKKTRawAllExtents
