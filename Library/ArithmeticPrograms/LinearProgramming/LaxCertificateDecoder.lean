import Lax109476Proofs.WordDecoding

/-!
# Decode Lax exact-LP certificate words

The public LP library already proves round trips for the rational and vector
payloads. This module only reads the three outcome tags and checks that no
trailing words remain. Runtime of the parser is a separate obligation.
-/

namespace FairDivision.Optimization.LaxCertificateDecoder

open Lax109476.RationalEncoding Lax109476.RationalCertificates
  Lax109476Proofs.WordDecoding

/-- Parse an exact rational LP certificate of known row and variable counts. -/
def readCertificate (m n : ℕ) : List ℕ → Option (Certificate m n)
  | 0 :: rest => do
      let (x, tail) ← readVector n rest
      let (y, tail) ← readVector m tail
      if tail.isEmpty then some (.optimal x y) else none
  | 1 :: rest => do
      let (y, tail) ← readVector m rest
      if tail.isEmpty then some (.infeasible y) else none
  | 2 :: rest => do
      let (x, tail) ← readVector n rest
      let (d, tail) ← readVector n tail
      if tail.isEmpty then some (.unbounded x d) else none
  | _ => none

/-- The decoder recovers every certificate produced by Lax's encoder. -/
theorem readCertificate_encode {m n : ℕ}
    (certificate : Certificate m n) :
    readCertificate m n (encodeCertificate certificate) = some certificate := by
  cases certificate with
  | optimal x y =>
      have hy : readVector m (encodeVector y) = some (y, []) := by
        simpa using readVector_encode m y []
      simp [readCertificate, encodeCertificate, readVector_encode, hy]
  | infeasible y =>
      have hy : readVector m (encodeVector y) = some (y, []) := by
        simpa using readVector_encode m y []
      simp [readCertificate, encodeCertificate, hy]
  | unbounded x d =>
      have hd : readVector n (encodeVector d) = some (d, []) := by
        simpa using readVector_encode n d []
      simp [readCertificate, encodeCertificate, readVector_encode, hd]

end FairDivision.Optimization.LaxCertificateDecoder
