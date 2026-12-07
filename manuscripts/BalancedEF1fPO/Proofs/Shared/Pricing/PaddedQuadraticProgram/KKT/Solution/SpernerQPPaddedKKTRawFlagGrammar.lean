import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawFlagToPrefix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrefixToRawFlag

/-!
# Exact pure grammar of the FE total reader validity flag

The costed reader reports success on an accepted physical header precisely
when the guarded pure prefix decoder succeeds. Its final suffix is then the
prefix decoder's suffix. The ordinary FE preprocessor applies the trailing
input check; the framed reply parser leaves the suffix for its next phase.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawFlagGrammar

open FairDivision.FE
open SpernerQPPaddedKKTRawPayloadTotalRAM

theorem flag_one_iff_prefix_exists
    (n m D C : ℕ) (xs : List ℕ)
    (hdim : n ≤ xs.length ∧ m ≤ xs.length ∧
      n * m ≤ xs.length) :
    flagAll xs n m 1 = 1 ↔
      ∃ (q : SpernerQPPaddedKKTQuery) (rest : List ℕ),
        readSpernerQPPaddedKKTQueryPrefix
          ([n, m, D, C] ++ xs) = some (q, rest) := by
  constructor
  · exact SpernerQPPaddedKKTRawFlagToPrefix.prefix_exists_of_flag_one
      n m D C xs hdim
  · rintro ⟨q, rest, hparse⟩
    exact SpernerQPPaddedKKTPrefixToRawFlag.flag_one_of_prefix
      n m D C xs rest q hparse

/-- The full-query decoder is the prefix parser followed by an empty-suffix
check, including malformed headers and rational fields. -/
theorem decode_query_eq_prefix_finish (xs : List ℕ) :
    decodeSpernerQPPaddedKKTQuery xs =
      (readSpernerQPPaddedKKTQueryPrefix xs).bind
        (fun qr => if qr.2.isEmpty then some qr.1 else none) := by
  match xs with
  | n :: m :: D :: C :: rest =>
      by_cases hg : n ≤ rest.length ∧ m ≤ rest.length ∧ n*m ≤ rest.length
      · simp only [decodeSpernerQPPaddedKKTQuery, readSpernerQPPaddedKKTQueryPrefix,
          hg, and_self, not_true_eq_false, ite_false, bind, Option.bind_assoc] <;> rfl
      · simp [decodeSpernerQPPaddedKKTQuery, readSpernerQPPaddedKKTQueryPrefix, hg]
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [decodeSpernerQPPaddedKKTQuery,
        readSpernerQPPaddedKKTQueryPrefix]

end FairDivision.FE.SpernerQPPaddedKKTRawFlagGrammar
