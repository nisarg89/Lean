import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRamAllocation
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadExtraction

/-!
# FE array allocation from the physical raw header

A successful query-prefix parse retains the first two physical words as its
actual dimensions, even for unreduced rational triples. Therefore the same
input-dependent zero-array extent function works for every accepted spelling
and for the framed query-plus-reply tape.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawAllocation

open Lax808846Proofs.Imp
open FairDivision.FE

/-- The physical header alone determines all FE workspace extents. -/
def rawExtent (xs : List ℕ) : String → ℕ :=
  SpernerQPPaddedKKTRamAllocation.extent
    (xs.headD 0) (xs.tail.headD 0)

theorem query_extents_of_prefix
    (xs tape reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h : readSpernerQPPaddedKKTQueryPrefix xs = some (q, reply)) :
    q.InputExtents (initEnv (rawExtent xs) tape) := by
  match xs with
  | n :: m :: D :: C :: payload =>
      obtain ⟨hn, hm, _, _, _⟩ :=
        spernerQPPaddedKKTRawPayloadWitness_of_prefix
          n m D C payload q reply h
      simpa [rawExtent, hn, hm] using
        SpernerQPPaddedKKTRamAllocation.query_extents q tape
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [readSpernerQPPaddedKKTQueryPrefix] at h

theorem flat_lp_extent_of_prefix
    (xs tape reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h : readSpernerQPPaddedKKTQueryPrefix xs = some (q, reply)) :
    Lax109476Proofs.RamEllipsoidStep.Extents "fe.lp"
      (spernerQPPaddedKKTRowCount q.n q.m *
          spernerQPPaddedKKTSplitCount q.n q.m +
        spernerQPPaddedKKTRowCount q.n q.m +
          spernerQPPaddedKKTSplitCount q.n q.m)
      (initEnv (rawExtent xs) tape) := by
  match xs with
  | n :: m :: D :: C :: payload =>
      obtain ⟨hn, hm, _, _, _⟩ :=
        spernerQPPaddedKKTRawPayloadWitness_of_prefix
          n m D C payload q reply h
      have hflat : Lax109476Proofs.RamEllipsoidStep.Extents "fe.lp"
          (spernerQPPaddedKKTRowCount n m *
              spernerQPPaddedKKTSplitCount n m +
            spernerQPPaddedKKTRowCount n m +
              spernerQPPaddedKKTSplitCount n m)
          (initEnv (SpernerQPPaddedKKTRamAllocation.extent n m) tape) :=
        SpernerQPPaddedKKTRamAllocation.flat_lp_extent n m tape
      simpa [rawExtent, hn, hm] using hflat
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [readSpernerQPPaddedKKTQueryPrefix] at h

end FairDivision.FE.SpernerQPPaddedKKTRawAllocation
