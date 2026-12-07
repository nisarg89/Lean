import ArithmeticPrograms.Rational.RationalTableEntryStream

/-!
# Parsing the framed dimensions of a rational FE instance

A dimension uses a unary code for the length of its binary body. The prefix
parser returns the dimension and the unconsumed stream. The proof relies on
Mathlib's exact `decode_encodeNat` and the established binary length lemma.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Consume a unary run of `true` bits terminated by `false`. -/
def parseUnarySize : List Bool → Option (ℕ × List Bool)
  | false :: tail => some (0, tail)
  | true :: tail => do
      let (size, rest) ← parseUnarySize tail
      pure (size + 1, rest)
  | [] => none

/-- A written unary size is consumed exactly, preserving the tail. -/
theorem parseUnarySize_replicate (size : ℕ) (tail : List Bool) :
    parseUnarySize (List.replicate size true ++ false :: tail) =
      some (size, tail) := by
  induction size with
  | zero => rfl
  | succ size ih =>
      change parseUnarySize (true :: (List.replicate size true ++ false :: tail)) =
        some (size + 1, tail)
      simp [parseUnarySize, ih]

/-- Consume a length-prefixed binary natural number from a stream. -/
def decodeLengthPrefixedNatPrefix (bits : List Bool) :
    Option (ℕ × List Bool) := do
  let (size, rest) ← parseUnarySize bits
  if size ≤ rest.length then
    pure (Computability.decodeNat (rest.take size), rest.drop size)
  else
    none

/-- A written dimension is decoded exactly, preserving any following bits. -/
theorem decodeLengthPrefixedNatPrefix_append (k : ℕ)
    (tail : List Bool) :
    decodeLengthPrefixedNatPrefix (lengthPrefixedNatBits k ++ tail) =
      some (k, tail) := by
  simp [decodeLengthPrefixedNatPrefix, lengthPrefixedNatBits,
    parseUnarySize_replicate, encodeNat_length]

/-- Parse the two dimension fields, leaving the table stream untouched. -/
def decodeRationalDimensionsPrefix (bits : List Bool) :
    Option ((ℕ × ℕ) × List Bool) := do
  let (n, rest) ← decodeLengthPrefixedNatPrefix bits
  let (m, tail) ← decodeLengthPrefixedNatPrefix rest
  pure ((n, m), tail)

/-- Both dimension fields are recovered from a concatenated instance. -/
theorem decodeRationalDimensionsPrefix_append (n m : ℕ)
    (tail : List Bool) :
    decodeRationalDimensionsPrefix
      (lengthPrefixedNatBits n ++ lengthPrefixedNatBits m ++ tail) =
        some ((n, m), tail) := by
  simp [decodeRationalDimensionsPrefix,
    decodeLengthPrefixedNatPrefix_append, List.append_assoc]

end FairDivision.FE
