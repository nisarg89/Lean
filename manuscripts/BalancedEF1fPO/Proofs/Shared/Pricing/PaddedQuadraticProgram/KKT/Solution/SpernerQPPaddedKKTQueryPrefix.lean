import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Mathlib.Tactic

/-!
# Self-parsing FE query prefix followed by an exact LP reply

The FE query header supplies `n,m`, and the remaining field counts are
then fixed. Thus a concatenation of query words and solver reply words
has an unambiguous, guarded split with no extra separator or length
header. The binary encoding respects list concatenation exactly.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding

def spernerQPPaddedKKTQueryWordCount (n m : ℕ) : ℕ :=
  4 + 3 * (n * m) + 9 + 9 * n + 3 * m

theorem SpernerQPPaddedKKTQuery.encode_length
    (q : SpernerQPPaddedKKTQuery) :
    q.encode.length = spernerQPPaddedKKTQueryWordCount q.n q.m := by
  simp [SpernerQPPaddedKKTQuery.encode,
    SpernerQPPaddedKKTQuery.payload,
    spernerQPPaddedKKTQueryWordCount,
    encodeRows_length, encodeVector_length,
    encodeRational, List.length_append]
  ring

/-- The remainder is left untouched for the LP certificate reader. -/
def readSpernerQPPaddedKKTQueryPrefix : List ℕ →
    Option (SpernerQPPaddedKKTQuery × List ℕ)
  | n :: m :: D :: C :: rest => do
      if ¬(n ≤ rest.length ∧ m ≤ rest.length ∧ n * m ≤ rest.length) then
        none
      else
        let (v, rest) ← readRows m n rest
        let (rho, rest) ← readRational rest
        let (M₀, rest) ← readRational rest
        let (lam, rest) ← readRational rest
        let (w, rest) ← readVector n rest
        let (xi, rest) ← readVector n rest
        let (price, rest) ← readVector m rest
        let (positiveXi, rest) ← readVector n rest
        some ({
          n := n, m := m, v := v,
          rho := rho, M₀ := M₀, lam := lam, w := w,
          x := {xi := xi, price := price, positiveXi := positiveXi},
          D := D, C := C
        }, rest)
  | _ => none

theorem readSpernerQPPaddedKKTQueryPrefix_encode_append
    (q : SpernerQPPaddedKKTQuery) (reply : List ℕ) :
    readSpernerQPPaddedKKTQueryPrefix (q.encode ++ reply) =
      some (q, reply) := by
  obtain ⟨n, m, v, rho, M₀, lam, w, x, D, C⟩ := q
  obtain ⟨xi, price, positiveXi⟩ := x
  have hguard := SpernerQPPaddedKKTQuery.payload_guard
    ({n := n, m := m, v := v, rho := rho, M₀ := M₀,
      lam := lam, w := w,
      x := {xi := xi, price := price, positiveXi := positiveXi},
      D := D, C := C} : SpernerQPPaddedKKTQuery)
  let payload := encodeRows v ++ encodeRational rho ++
    encodeRational M₀ ++ encodeRational lam ++
    encodeVector w ++ encodeVector xi ++
    encodeVector price ++ encodeVector positiveXi
  have hbase : n ≤ payload.length ∧ m ≤ payload.length ∧
      n * m ≤ payload.length := by
    simpa [payload, SpernerQPPaddedKKTQuery.payload,
      List.append_assoc] using hguard
  have hguard' : n ≤ (payload ++ reply).length ∧
      m ≤ (payload ++ reply).length ∧
      n * m ≤ (payload ++ reply).length := by
    simp only [List.length_append]
    omega
  simp [SpernerQPPaddedKKTQuery.encode,
    SpernerQPPaddedKKTQuery.payload,
    readSpernerQPPaddedKKTQueryPrefix,
    payload, hguard', readRows_encode, readRational_encode,
    readVector_encode, List.append_assoc]
  simpa only [payload, List.length_append, Nat.add_assoc] using hguard'

end FairDivision.FE
