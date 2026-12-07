import ArithmeticPrograms.Rational.RationalEntryStream

/-!
# Decoding a known-length list of rational entries

The table dimensions determine how many rational entries follow them. This
module parses that many framed entries and proves exact recovery of the list
and the trailing bitstream. It uses the already proved one-entry prefix parser.
Reconstructing the dependent `Fin n → Fin m → ℚ` table from the list remains
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Concatenated self-delimiting rational entries. -/
def rationalEntriesBits (entries : List ℚ) : List Bool :=
  entries.flatMap rationalEntryBits

/-- Consume exactly `count` framed rational entries and return the tail. -/
def decodeRationalEntries : ℕ → List Bool →
    Option (List ℚ × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits => do
      let (q, rest) ← decodeRationalEntryPrefix bits
      let (qs, tail) ← decodeRationalEntries count rest
      pure (q :: qs, tail)

/-- Known-length concatenation is decoded exactly and leaves its tail. -/
theorem decodeRationalEntries_append (entries : List ℚ)
    (tail : List Bool) :
    decodeRationalEntries entries.length
      (rationalEntriesBits entries ++ tail) =
        some (entries, tail) := by
  induction entries with
  | nil => simp [rationalEntriesBits, decodeRationalEntries]
  | cons q rest ih =>
      simp only [rationalEntriesBits] at ih
      simp [rationalEntriesBits, decodeRationalEntries,
        decodeRationalEntryPrefix_append, ih, List.append_assoc]

end FairDivision.FE
