import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords
import Lax109476Proofs.DecodingSizeBounds

/-!
# Binary size of a decoded FE recovery query

The imported Lax decoding-size lemmas already show that reducing each
rational triple cannot increase its binary size.  Applying them to every
field of the FE query gives the crucial bound for arbitrary accepted input
spellings.  Thus the total preprocessor need not reject unreduced rational
triples or re-encode and compare the entire input tape.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax759944.BinaryWordEncoding
open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.DecodingSizeBounds
open Lax109476Proofs.EncodingSize

theorem spernerQPPaddedKKTQuery_decode_bitSize_le
    (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (h : decodeSpernerQPPaddedKKTQuery xs = some q) :
    bitSize q.encode ≤ bitSize xs := by
  match xs with
  | n :: m :: D :: C :: input =>
    simp only [decodeSpernerQPPaddedKKTQuery] at h
    split_ifs at h with hguard
    · obtain ⟨⟨v, afterV⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rho, afterRho⟩, hrho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨M₀, afterM₀⟩, hM₀, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨lam, afterLam⟩, hlam, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨w, afterW⟩, hw, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨xi, afterXi⟩, hxi, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨price, afterPrice⟩, hprice, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨positiveXi, afterPos⟩, hpositiveXi, h⟩ :=
        Option.bind_eq_some_iff.mp h
      split_ifs at h with hnil
      · have hnil' : afterPos = [] := by
          cases afterPos with
          | nil => rfl
          | cons a tail => simp at hnil
        subst afterPos
        simp only [Option.some.injEq] at h
        subst q
        have hV := readRows_size n m input v afterV hv
        have hRho := readRational_size afterV rho afterRho hrho
        have hM₀ := readRational_size afterRho M₀ afterM₀ hM₀
        have hLam := readRational_size afterM₀ lam afterLam hlam
        have hW := readVector_size n afterLam w afterW hw
        have hXi := readVector_size n afterW xi afterXi hxi
        have hPrice := readVector_size m afterXi price afterPrice hprice
        have hPos := readVector_size n afterPrice positiveXi [] hpositiveXi
        simp only [SpernerQPPaddedKKTQuery.encode,
          SpernerQPPaddedKKTQuery.payload, bitSize_cons,
          bitSize_append, bitSize_nil] at hV hRho hM₀ hLam hW hXi hPrice hPos ⊢
        omega
  | [] | [_] | [_, _] | [_, _, _] =>
    simp [decodeSpernerQPPaddedKKTQuery] at h

end FairDivision.FE
