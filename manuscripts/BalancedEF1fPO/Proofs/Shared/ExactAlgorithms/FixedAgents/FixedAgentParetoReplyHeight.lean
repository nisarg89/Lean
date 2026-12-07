import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoTotalReplyRAM
import ArithmeticPrograms.LinearProgramming.LaxCertificateBitWordBounds
import ArithmeticPrograms.LinearProgramming.LaxCertificatePayloadHeight
import ArithmeticPrograms.LinearProgramming.Machines.LaxExactLPCallTM2
import Mathlib.Tactic

/-!
# Parser width from the actual exact solver output

Canonical Lax rational words contain each reduced numerator and
denominator literally. Consequently the total reply parser's payload
height bound follows from the solver's binary output-size polynomial;
no separate height oracle is needed.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open Lax109476Proofs.RationalArithmeticBounds
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization

/-- The all-tag parser now needs only the certificate's word-size cap,
plus its physical input and scratch-array framing. -/
theorem rationalParetoTotalReply_of_word_bound_spec
    {n m : ℕ}
    (cert : Certificate
      (rationalParetoLaxRows n m)
      (rationalParetoLaxColumns n m))
    (B C : ℕ) (source : String)
    (hB : 2 ^ (C + 1) + 2 < B)
    (hN : rationalParetoLaxColumns n m +
      rationalParetoLaxRows n m < B)
    (hReply : bitSize (encodeCertificate cert) ≤ C) :
    let N := rationalParetoLaxColumns n m +
      rationalParetoLaxRows n m
    Lax808846Proofs.Reasoning.Spec B
      (fun σ => Lax109476Proofs.RamRationalArrays.Represents
          source (List.replicate N 0) σ ∧
        σ.inp = encodeCertificate cert ∧
        σ.vars "input.remaining" =
          (encodeCertificate cert).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N ∧
        σ.vars "fe.margin.index" =
          (rationalParetoColumnCode n m (.inr ())).val)
      (rationalParetoOptimalReplyCommand source)
      (fun σ τ => τ.out = σ.out ++
        [rationalParetoCertificateBit cert])
      (((36 * (2 ^ (C + 1)).size + 82) * N + 40) + 30) := by
  have hWords := words_le_two_pow_of_bitSize_le
    (encodeCertificate cert) C hReply
  have hLength := length_lt_two_pow_of_bitSize_le
    (encodeCertificate cert) C hReply
  have hHeight : ∀ (x : Fin (rationalParetoLaxColumns n m) → ℚ)
      (y : Fin (rationalParetoLaxRows n m) → ℚ),
      cert = .optimal x y →
      ∀ j : Fin (rationalParetoLaxColumns n m +
        rationalParetoLaxRows n m),
        Height (flatOptimalPayload x y j)
          (2 ^ (C + 1)) := by
    intro x y hcert
    subst cert
    exact rationalPareto_optimalPayload_height_of_reply_words
      x y (2 ^ (C + 1)) hWords
  exact rationalParetoTotalReply_spec cert B
    (2 ^ (C + 1)) source
    (by omega) (by omega) (Nat.one_le_pow (C + 1) 2 (by decide))
    hN (hLength.trans (by omega)) hWords hHeight

end FairDivision.FE
