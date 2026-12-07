import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterRAM
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# A unique finite-alphabet delimiter for paired Boolean word tapes

The pinned natural-word encoding maps numeric Boolean cells only to
`separator` and `one`. The third alphabet cell, `zero`, can therefore
separate the circuit word, graph word, and HZ answer word without a
length counter in the finite TM2 control. These exact split and round
trip facts are the input-language contract for the source/answer product
machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairSymbolDelimiter

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM

/-- The two possible natural Boolean cells have explicit pinned
three-symbol encodings. -/
theorem encodeBitWord_false :
    encodeNat (bitWord false) = [.separator] := by
  simp [bitWord, encodeNat]

theorem encodeBitWord_true :
    encodeNat (bitWord true) = [.separator, .one] := by
  simp [bitWord, encodeNat]

/-- The spare `zero` symbol never occurs in a numeric encoding of a
Boolean word. This is the reason the delimiter is unambiguous. -/
theorem zero_not_mem_encode_bitWords
    (bits : List Bool) :
    Symbol.zero ∉ encode (bitWords bits) := by
  induction bits with
  | nil => simp [bitWords, encode]
  | cons b rest ih =>
      cases b
      · simpa [bitWords, encode, encodeBitWord_false]
          using ih
      · simpa [bitWords, encode, encodeBitWord_true]
          using ih

/-- One exact finite-alphabet pair input for the product machine. -/
def pairSymbols
    (source answer : List Bool) : List Symbol :=
  encode (bitWords source) ++
    [.zero] ++ encode (bitWords answer)

/-- The source copy and answer copy can be found by a finite scan for
the first spare alphabet symbol. -/
def firstSegment (xs : List Symbol) : List Symbol :=
  xs.takeWhile (· != .zero)

def afterFirstDelimiter (xs : List Symbol) : List Symbol :=
  (xs.dropWhile (· != .zero)).drop 1

theorem takeWhile_append_delimiter
    («prefix» tail : List Symbol)
    (hzero : Symbol.zero ∉ «prefix») :
    firstSegment («prefix» ++ .zero :: tail) = «prefix» := by
  induction «prefix» with
  | nil => simp [firstSegment]
  | cons a rest ih =>
      have ha : a ≠ Symbol.zero := by
        intro h
        apply hzero
        simp [h]
      have hrest : Symbol.zero ∉ rest := by
        intro h
        apply hzero
        simp [h]
      simpa [firstSegment, List.takeWhile, ha] using
        ih hrest

theorem dropWhile_append_delimiter
    («prefix» tail : List Symbol)
    (hzero : Symbol.zero ∉ «prefix») :
    afterFirstDelimiter («prefix» ++ .zero :: tail) = tail := by
  induction «prefix» with
  | nil => simp [afterFirstDelimiter]
  | cons a rest ih =>
      have ha : a ≠ Symbol.zero := by
        intro h
        apply hzero
        simp [h]
      have hrest : Symbol.zero ∉ rest := by
        intro h
        apply hzero
        simp [h]
      simpa [afterFirstDelimiter, List.dropWhile, ha] using
        ih hrest

/-- The public source and HZ answer are separated exactly, including
empty and malformed Boolean source words. -/
theorem pairSymbols_split
    (source answer : List Bool) :
    firstSegment (pairSymbols source answer) =
        encode (bitWords source) ∧
    afterFirstDelimiter (pairSymbols source answer) =
        encode (bitWords answer) := by
  constructor
  · simpa [pairSymbols, List.append_assoc] using
      takeWhile_append_delimiter
        (encode (bitWords source))
        (encode (bitWords answer))
        (zero_not_mem_encode_bitWords source)
  · simpa [pairSymbols, List.append_assoc] using
      dropWhile_append_delimiter
        (encode (bitWords source))
        (encode (bitWords answer))
        (zero_not_mem_encode_bitWords source)

/-- The product's output carries a retained source copy, the selected
graph word, and the untouched HZ answer. -/
def tripleSymbols
    (source : List Bool) (graph : List ℕ)
    (answer : List Bool) : List Symbol :=
  encode (bitWords source) ++ [.zero] ++
    encode graph ++ [.zero] ++
      encode (bitWords answer)

/-- The first split of a triple retains the entire source, while the
second split exposes the graph and answer segments. The graph output
must be a Boolean numeric word, as it is for the total graph producer. -/
theorem tripleSymbols_split
    (source graphBits answer : List Bool) :
    firstSegment
      (tripleSymbols source (bitWords graphBits) answer) =
        encode (bitWords source) ∧
    firstSegment
      (afterFirstDelimiter
        (tripleSymbols source (bitWords graphBits) answer)) =
        encode (bitWords graphBits) ∧
    afterFirstDelimiter
      (afterFirstDelimiter
        (tripleSymbols source (bitWords graphBits) answer)) =
        encode (bitWords answer) := by
  have hfirst := takeWhile_append_delimiter
    (encode (bitWords source))
    (encode (bitWords graphBits) ++
      .zero :: encode (bitWords answer))
    (zero_not_mem_encode_bitWords source)
  have htail := dropWhile_append_delimiter
    (encode (bitWords source))
    (encode (bitWords graphBits) ++
      .zero :: encode (bitWords answer))
    (zero_not_mem_encode_bitWords source)
  have hgraph := takeWhile_append_delimiter
    (encode (bitWords graphBits))
    (encode (bitWords answer))
    (zero_not_mem_encode_bitWords graphBits)
  have hanswer := dropWhile_append_delimiter
    (encode (bitWords graphBits))
    (encode (bitWords answer))
    (zero_not_mem_encode_bitWords graphBits)
  constructor
  · simpa [tripleSymbols, List.append_assoc] using hfirst
  constructor
  · rw [show afterFirstDelimiter
        (tripleSymbols source (bitWords graphBits) answer) =
          encode (bitWords graphBits) ++
            .zero :: encode (bitWords answer) by
        simpa [tripleSymbols, List.append_assoc] using htail]
    exact hgraph
  · rw [show afterFirstDelimiter
        (tripleSymbols source (bitWords graphBits) answer) =
          encode (bitWords graphBits) ++
            .zero :: encode (bitWords answer) by
        simpa [tripleSymbols, List.append_assoc] using htail]
    exact hanswer

end HZBooleanPairSymbolDelimiter
end FairDivision.FE.Hardness
