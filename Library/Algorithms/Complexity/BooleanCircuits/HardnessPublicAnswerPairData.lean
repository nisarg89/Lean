import ArithmeticPrograms.Rational.RationalDimensionStream

/-! Exact existing public source/answer frame definitions, without market proof imports. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- An unambiguous input encoding for the pair consisting of a source
instance word and an expanded answer word. The first word has a framed
length; the remaining suffix is the second word. -/
def pureFanoutAnswerPairBits (words : List Bool × List Bool) : List Bool :=
  FairDivision.FE.lengthPrefixedNatBits words.1.length ++
    words.1 ++ words.2

/-- Parse the source-word length and then split the answer suffix. The
parser rejects a declared source length larger than the remaining data. -/
def decodePureFanoutAnswerPairBits (bits : List Bool) :
    Option (List Bool × List Bool) := do
  let (sourceLength, rest) ←
    FairDivision.FE.decodeLengthPrefixedNatPrefix bits
  if sourceLength ≤ rest.length then
    some (rest.take sourceLength, rest.drop sourceLength)
  else
    none

/-- The pair input format has an exact, unambiguous round trip. -/
theorem decodePureFanoutAnswerPairBits_roundtrip
    (source answer : List Bool) :
    decodePureFanoutAnswerPairBits
        (pureFanoutAnswerPairBits (source, answer)) =
      some (source, answer) := by
  simp [decodePureFanoutAnswerPairBits,
    pureFanoutAnswerPairBits,
    FairDivision.FE.decodeLengthPrefixedNatPrefix_append]

/-- Reuse the established self-delimiting source-word frame for a pair
of a Pure-Circuit instance and an HZ answer. -/
def offsetHZAnswerPairBits
    (words : List Bool × List Bool) : List Bool :=
  pureFanoutAnswerPairBits words

/-- The paired input frame is exact on every pair of Boolean words. -/
theorem offsetHZAnswerPairBits_roundtrip
    (source answer : List Bool) :
    decodePureFanoutAnswerPairBits
      (offsetHZAnswerPairBits (source, answer)) =
        some (source, answer) := by
  exact decodePureFanoutAnswerPairBits_roundtrip
    source answer

end FairDivision.FE.Hardness
