import ArithmeticPrograms.Rational.RationalTableBitstream

/-!
# Parsing one framed rational entry from a bitstream

The existing `rationalEntryEncoding` decodes a single complete entry. A table
file concatenates framed entries, so a streaming parser must also return the
unconsumed tail. Every three-bit symbol starts with `true`; the one-bit
`false` marker ends the current entry. This module proves exact prefix
recovery without asserting a machine-time bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Parse the finite-alphabet symbols of one rational and return the rest
of the Boolean stream. -/
def parseRationalEntryPrefix : List Bool →
    Option (List (Bool ⊕ Bool) × List Bool)
  | false :: tail => some ([], tail)
  | true :: false :: b :: tail =>
      (parseRationalEntryPrefix tail).map
        (fun p => (Sum.inl b :: p.1, p.2))
  | true :: true :: b :: tail =>
      (parseRationalEntryPrefix tail).map
        (fun p => (Sum.inr b :: p.1, p.2))
  | _ => none

/-- The prefix parser consumes precisely one framed symbol stream. -/
theorem parseRationalEntryPrefix_symbols
    (symbols : List (Bool ⊕ Bool)) (tail : List Bool) :
    parseRationalEntryPrefix
      (symbols.flatMap rationalSymbolBits ++ false :: tail) =
        some (symbols, tail) := by
  induction symbols with
  | nil => rfl
  | cons s rest ih =>
      cases s with
      | inl b =>
          simp [rationalSymbolBits, parseRationalEntryPrefix, ih]
      | inr b =>
          simp [rationalSymbolBits, parseRationalEntryPrefix, ih]

/-- Decode one rational entry while preserving the remaining bitstream. -/
def decodeRationalEntryPrefix (bits : List Bool) :
    Option (ℚ × List Bool) := do
  let (symbols, tail) ← parseRationalEntryPrefix bits
  let q ← rationalBinaryEncoding.decode symbols
  pure (q, tail)

/-- A concatenated rational entry is decoded exactly and leaves its tail. -/
theorem decodeRationalEntryPrefix_append (q : ℚ)
    (tail : List Bool) :
    decodeRationalEntryPrefix (rationalEntryBits q ++ tail) =
      some (q, tail) := by
  simp [decodeRationalEntryPrefix, rationalEntryBits,
    parseRationalEntryPrefix_symbols,
    rationalBinaryEncoding.decode_encode]

end FairDivision.FE
