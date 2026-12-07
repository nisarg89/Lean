import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeUnarySemantic
import ArithmeticPrograms.Rational.RationalDimensionStream
import Mathlib.Tactic

/-!
# Exact semantic cases for the public self-delimiting header

A successful natural header has one unary terminator and exactly the
advertised number of binary bits. Failure is either an unterminated
unary run or a binary body shorter than the advertised count. These
are the two malformed-header branches of the physical source reader.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeHeaderSemantic

open CircuitSafeUnarySemantic LiteralBitEmitterRAM

/-- Every successful public natural-header parse has an exact
one-run, zero terminator, binary body, and residual suffix. -/
theorem decodeLengthPrefixedNatPrefix_success_shape
    (bits : List Bool) (n : ℕ) (tail : List Bool)
    (hdecode :
      FairDivision.FE.decodeLengthPrefixedNatPrefix bits =
        some (n, tail)) :
    ∃ k body,
      body.length = k ∧
      bits =
        List.replicate k true ++ false ::
          (body ++ tail) ∧
      n = Computability.decodeNat body := by
  cases hu : FairDivision.FE.parseUnarySize bits with
  | none =>
      simp [FairDivision.FE.decodeLengthPrefixedNatPrefix,
        hu] at hdecode
  | some kt =>
      rcases kt with ⟨k, rest⟩
      by_cases hk : k ≤ rest.length
      · have hparsed :
            Computability.decodeNat (rest.take k) = n ∧
            rest.drop k = tail := by
          simpa [FairDivision.FE.decodeLengthPrefixedNatPrefix,
            hu, hk] using hdecode
        rcases hparsed with ⟨hn, htail⟩
        refine ⟨k, rest.take k, List.length_take_of_le hk,
          ?_, hn.symm⟩
        calc
          bits = List.replicate k true ++
              false :: rest :=
            parseUnarySize_success_shape bits k rest hu
          _ = List.replicate k true ++
              false :: (rest.take k ++ rest.drop k) := by
            rw [List.take_append_drop]
          _ = List.replicate k true ++
              false :: (rest.take k ++ tail) := by
            rw [htail]
      · simp [FairDivision.FE.decodeLengthPrefixedNatPrefix,
          hu, hk] at hdecode

/-- These are all ways a public natural field can fail to decode. -/
theorem decodeLengthPrefixedNatPrefix_failure_cases
    (bits : List Bool)
    (hdecode :
      FairDivision.FE.decodeLengthPrefixedNatPrefix bits =
        none) :
    FairDivision.FE.parseUnarySize bits = none ∨
      ∃ k rest,
        FairDivision.FE.parseUnarySize bits =
          some (k, rest) ∧
        rest.length < k := by
  cases hu : FairDivision.FE.parseUnarySize bits with
  | none =>
      exact Or.inl rfl
  | some kt =>
      rcases kt with ⟨k, rest⟩
      by_cases hk : k ≤ rest.length
      · simp [FairDivision.FE.decodeLengthPrefixedNatPrefix,
          hu, hk] at hdecode
      · exact Or.inr ⟨k, rest, rfl, by omega⟩

/-- The binary body selected by a successful public parse is no
longer than the whole physical word. -/
theorem decoded_body_length_le_input
    (bits : List Bool) (n : ℕ) (tail : List Bool)
    (hdecode :
      FairDivision.FE.decodeLengthPrefixedNatPrefix bits =
        some (n, tail)) :
    ∃ k body,
      body.length = k ∧
      bits =
        List.replicate k true ++ false ::
          (body ++ tail) ∧
      k + 1 + k + tail.length = bits.length := by
  obtain ⟨k, body, hlen, hshape, _⟩ :=
    decodeLengthPrefixedNatPrefix_success_shape
      bits n tail hdecode
  refine ⟨k, body, hlen, hshape, ?_⟩
  rw [hshape]
  simp only [List.length_append,
    List.length_cons, List.length_replicate]
  omega

/-- A failed unary prefix is exactly the missing-terminator case,
so its physical words are all ones. -/
theorem failed_unary_header_word_shape
    (bits : List Bool)
    (hparse :
      FairDivision.FE.parseUnarySize bits = none) :
    bitWords bits = List.replicate bits.length 1 := by
  rw [parseUnarySize_failure_all_true bits hparse]
  simp [bitWords, bitWord]

end CircuitSafeHeaderSemantic
end FairDivision.FE.Hardness
