import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawAllocation
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryFinishGrammar

/-!
# Mask extent for any accepted physical FE query spelling

The first two physical words determine the mask-array length, including
when subsequent rational triples are unreduced.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawMaskAllocation

open Lax808846Proofs.Imp
open FairDivision.FE

theorem mask_extent_of_prefix (xs tape reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h : readSpernerQPPaddedKKTQueryPrefix xs = some (q, reply)) :
    ((initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs) tape).arrs
      "fe.mask").length = spernerQPRowCount q.n q.m := by
  match xs with
  | n :: m :: D :: C :: payload =>
      obtain ⟨hn, hm, _, _, _⟩ :=
        spernerQPPaddedKKTRawPayloadWitness_of_prefix
          n m D C payload q reply h
      simpa [SpernerQPPaddedKKTRawAllocation.rawExtent, hn, hm]
        using SpernerQPPaddedKKTRamAllocation.mask_extent n m tape
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [readSpernerQPPaddedKKTQueryPrefix] at h

end FairDivision.FE.SpernerQPPaddedKKTRawMaskAllocation
