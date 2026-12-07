import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTMaskWordBridge

/-!
# Total semantic FE query-to-exact-LP preprocessor

Canonical query words decode to the literal FE data and the detected tight-row
mask. The resulting word list is exactly the padded KKT program accepted by
the imported Lax solver. Malformed query tapes return the empty list, making
the preprocessor total. A costed machine for this pure function remains to be
proved; in particular it must compute the row mask and populate the flat LP
array before calling the costed writer.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding

def SpernerQPPaddedKKTQuery.programWords
    (q : SpernerQPPaddedKKTQuery) : List ℕ :=
  encodeProgram
    (spernerQPPaddedKKTProgram
      q.v q.rho q.M₀ q.lam q.w
      (spernerQPPaddedDetectedMask
        q.v q.rho q.M₀ q.w q.x q.D q.C))

def spernerQPPaddedKKTPrepareWords (words : List ℕ) : List ℕ :=
  match decodeSpernerQPPaddedKKTQuery words with
  | some q => q.programWords
  | none => []

theorem spernerQPPaddedKKTPrepareWords_encode
    (q : SpernerQPPaddedKKTQuery) :
    spernerQPPaddedKKTPrepareWords q.encode = q.programWords := by
  simp [spernerQPPaddedKKTPrepareWords,
    decodeSpernerQPPaddedKKTQuery_encode]

end FairDivision.FE
