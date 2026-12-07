import ArithmeticPrograms.Rational.RationalEntryStream
import Mathlib.Tactic

/-!
# Mathlib's arbitrary-word binary decoding exposed as a structural program

A restricted-HZ answer may contain a noncanonical rational code that the
public FE parser nevertheless accepts. Mathlib's binary natural decoder
handles such strings: in particular, a trailing zero is interpreted through
`PosNum.bit0` rather than discarded. This module spells out its recursion
and proves that the direct rational-symbol decoder agrees on every finite
alphabet string, including interleaved numerator and denominator tags.
This is the specification for the remaining RAM bitstream parser.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Natural value of Mathlib's positive-binary decoder, including its
noncanonical trailing-zero convention. -/
def decodePositiveBits : List Bool → ℕ
  | [] => 1
  | false :: rest => 2 * decodePositiveBits rest
  | true :: [] => 1
  | true :: rest => 2 * decodePositiveBits rest + 1

/-- Structural equality with Mathlib's positive-binary decoder on all bit
strings. -/
theorem decodePositiveBits_eq (bits : List Bool) :
    decodePositiveBits bits =
      (Computability.decodePosNum bits : ℕ) := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false =>
          simp [decodePositiveBits,
            Computability.decodePosNum,
            PosNum.cast_bit0, ih, two_mul]
      | true =>
          cases rest with
          | nil => rfl
          | cons b tail =>
              simp [decodePositiveBits,
                Computability.decodePosNum,
                PosNum.cast_bit1, ih, two_mul]

/-- The public decoder is zero only on an empty stream; otherwise it uses
the positive-binary recursion above. -/
def decodeNaturalBits (bits : List Bool) : ℕ :=
  if bits.isEmpty then 0 else decodePositiveBits bits

theorem decodeNaturalBits_eq (bits : List Bool) :
    decodeNaturalBits bits = Computability.decodeNat bits := by
  cases bits with
  | nil => rfl
  | cons b rest =>
      simp [decodeNaturalBits, Computability.decodeNat,
        Computability.decodeNum, decodePositiveBits_eq]

/-- Even a noncanonical decoded positive binary value needs at most one
extra bit beyond the length of its input stream. -/
theorem decodePositiveBits_lt_pow (bits : List Bool) :
    decodePositiveBits bits < 2 ^ (bits.length + 1) := by
  induction bits with
  | nil => norm_num [decodePositiveBits]
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [decodePositiveBits, List.length_cons]
          rw [pow_succ]
          omega
      | true =>
          cases rest with
          | nil => norm_num [decodePositiveBits]
          | cons b tail =>
              simp only [List.length_cons, pow_succ] at ih
              simp only [decodePositiveBits, List.length_cons, pow_succ]
              omega

/-- A machine word larger than `2^(L+1)` safely holds a natural decoded
from any input bit string of length at most `L`. -/
theorem decodeNaturalBits_lt_pow (bits : List Bool) :
    decodeNaturalBits bits < 2 ^ (bits.length + 1) := by
  cases bits with
  | nil => norm_num [decodeNaturalBits]
  | cons b rest =>
      simpa [decodeNaturalBits] using
        decodePositiveBits_lt_pow (b :: rest)

/-- The product code filters numerator and denominator symbols separately;
it does not require the tags to occur in canonical order. -/
def decodeRationalSymbolsDirect
    (symbols : List (Bool ⊕ Bool)) : ℚ :=
  mkRat
    (Equiv.intEquivNat.symm
      (decodeNaturalBits
        (symbols.filterMap Sum.getLeft?)))
    (decodeNaturalBits
      (symbols.filterMap Sum.getRight?))

/-- Every finite-alphabet string decodes to the same rational under the
direct structural program and Mathlib's product encoding. -/
theorem rationalBinaryEncoding_decode_direct
    (symbols : List (Bool ⊕ Bool)) :
    FairDivision.FE.rationalBinaryEncoding.decode symbols =
      some (decodeRationalSymbolsDirect symbols) := by
  simp [FairDivision.FE.rationalBinaryEncoding,
    FairDivision.FE.integerBinaryEncoding,
    Computability.encodingProd,
    Computability.encodingNatBool,
    decodeRationalSymbolsDirect,
    ← decodeNaturalBits_eq]

/-- A malformed denominator track that decodes to zero is still an
accepted rational value under Mathlib's total `mkRat`; it decodes to zero.
The machine parser must mirror this case instead of rejecting it. -/
theorem decodeRationalSymbolsDirect_zero_denominator
    (symbols : List (Bool ⊕ Bool))
    (hzero : decodeNaturalBits
      (symbols.filterMap Sum.getRight?) = 0) :
    decodeRationalSymbolsDirect symbols = 0 := by
  simp [decodeRationalSymbolsDirect, hzero]

/-- The existing Boolean rational-entry parser factors through the direct
arbitrary-word natural decoder after its three-bit symbol traversal. -/
theorem decodeRationalEntryPrefix_direct
    (bits : List Bool) :
    FairDivision.FE.decodeRationalEntryPrefix bits =
      (FairDivision.FE.parseRationalEntryPrefix bits).map
        (fun pair =>
          (decodeRationalSymbolsDirect pair.1, pair.2)) := by
  unfold FairDivision.FE.decodeRationalEntryPrefix
  cases h : FairDivision.FE.parseRationalEntryPrefix bits with
  | none => simp [h]
  | some pair =>
      rcases pair with ⟨symbols, tail⟩
      simp [h, rationalBinaryEncoding_decode_direct]

end FairDivision.FE.Hardness
