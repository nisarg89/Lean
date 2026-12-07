import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import Lax109476Proofs.WordDecoding

/-!
# Uniform word-list grammar for an FE padded-KKT recovery query

The input carries its dimensions, rational valuation table, query scalars,
weights, approximate QP point, and denominator caps. The parser checks
dimension bounds against the physical payload before recursively reading
vectors. Hence malformed huge dimensions cannot trigger an unbounded
dimension-indexed parse on a short tape. This is a pure semantic grammar;
its costed machine realization is a separate proof obligation.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding

structure SpernerQPPaddedKKTQuery where
  n : ℕ
  m : ℕ
  v : Fin n → Fin m → ℚ
  rho : ℚ
  M₀ : ℚ
  lam : ℚ
  w : Fin n → ℚ
  x : SpernerRationalQPPoint n m
  D : ℕ
  C : ℕ

def SpernerQPPaddedKKTQuery.payload
    (q : SpernerQPPaddedKKTQuery) : List ℕ :=
  encodeRows q.v ++ encodeRational q.rho ++
    encodeRational q.M₀ ++ encodeRational q.lam ++
    encodeVector q.w ++ encodeVector q.x.xi ++
    encodeVector q.x.price ++ encodeVector q.x.positiveXi

def SpernerQPPaddedKKTQuery.encode
    (q : SpernerQPPaddedKKTQuery) : List ℕ :=
  [q.n, q.m, q.D, q.C] ++ q.payload

theorem SpernerQPPaddedKKTQuery.payload_guard
    (q : SpernerQPPaddedKKTQuery) :
    q.n ≤ q.payload.length ∧
      q.m ≤ q.payload.length ∧
      q.n * q.m ≤ q.payload.length := by
  have hlen : q.payload.length =
      3 * (q.n * q.m) + 9 + 9 * q.n + 3 * q.m := by
    simp [SpernerQPPaddedKKTQuery.payload,
      encodeRows_length, encodeVector_length,
      encodeRational, List.length_append] <;> ring
  rw [hlen]
  omega

/-- Guarded parser for arbitrary word lists. Canonical inputs pass the guard. -/
def decodeSpernerQPPaddedKKTQuery : List ℕ →
    Option SpernerQPPaddedKKTQuery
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
        if rest.isEmpty then
          some {
            n := n, m := m, v := v,
            rho := rho, M₀ := M₀, lam := lam, w := w,
            x := {xi := xi, price := price, positiveXi := positiveXi},
            D := D, C := C
          }
        else none
  | _ => none

theorem decodeSpernerQPPaddedKKTQuery_encode
    (q : SpernerQPPaddedKKTQuery) :
    decodeSpernerQPPaddedKKTQuery q.encode = some q := by
  obtain ⟨n, m, v, rho, M₀, lam, w, x, D, C⟩ := q
  obtain ⟨xi, price, positiveXi⟩ := x
  have hguard := SpernerQPPaddedKKTQuery.payload_guard
    ({n := n, m := m, v := v, rho := rho, M₀ := M₀,
      lam := lam, w := w,
      x := {xi := xi, price := price, positiveXi := positiveXi},
      D := D, C := C} : SpernerQPPaddedKKTQuery)
  dsimp only at hguard
  simp only [SpernerQPPaddedKKTQuery.encode, List.cons_append, List.nil_append]
  rw [decodeSpernerQPPaddedKKTQuery]
  rw [if_neg (not_not.mpr hguard)]
  have hlast : readVector n (encodeVector positiveXi) = some (positiveXi, []) := by
    simpa only [List.append_nil] using readVector_encode n positiveXi []
  simp [SpernerQPPaddedKKTQuery.encode,
    SpernerQPPaddedKKTQuery.payload,
    decodeSpernerQPPaddedKKTQuery,
    hguard, readRows_encode, readRational_encode,
    readVector_encode, List.append_assoc, hlast]

end FairDivision.FE
