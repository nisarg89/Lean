import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax759944.BinaryWordEncoding
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-! Generic Boolean/natural-symbol grammar, moved once from the market-pair
facade. The original tape grammar and bounds are unchanged. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.HZPublicAlphabetCodec

open Lax759944.BinaryWordEncoding
open FairDivision.FE.Hardness.LiteralBitEmitterRAM

/-- One public Boolean bit as the simulator's natural zero/one word. -/
def encodeBooleanCell : Bool → List Symbol
  | false => [.separator]
  | true => [.separator, .one]

/-- This is the exact pinned natural-word encoding, not merely a
length-equivalent substitute. -/
theorem encodeNat_bitWord (b : Bool) :
    encodeNat (bitWord b) = encodeBooleanCell b := by
  cases b <;>
    simp [bitWord, encodeNat,
      encodeBooleanCell]

/-- The simulator tape is a fixed letter expansion of the Boolean
word, with no context-dependent delimiters. -/
theorem encode_bitWords (bits : List Bool) :
    encode (bitWords bits) =
      bits.flatMap encodeBooleanCell := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      change encodeNat (bitWord b) ++ encode (bitWords rest) =
        encodeBooleanCell b ++ rest.flatMap encodeBooleanCell
      rw [encodeNat_bitWord, ih]

/-- A total parser for the image of the Boolean-cell expansion.
Malformed symbol tapes return `none`. -/
def decodeBooleanCells : List Symbol → Option (List Bool)
  | [] => some []
  | .separator :: .one :: rest =>
      (decodeBooleanCells rest).map (true :: ·)
  | .separator :: rest =>
      (decodeBooleanCells rest).map (false :: ·)
  | _ => none

/-- Every physical natural zero/one tape returns exactly its public
Boolean word after inverse symbol parsing. -/
theorem decodeBooleanCells_encode_bitWords
    (bits : List Bool) :
    decodeBooleanCells
      (encode (bitWords bits)) = some bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      cases b with
      | false =>
          cases rest with
          | nil => rfl
          | cons c tail =>
              change (decodeBooleanCells (encode (bitWords (c :: tail)))).map
                (false :: ·) = some (false :: c :: tail)
              rw [ih]
              rfl
      | true =>
          change (decodeBooleanCells (encode (bitWords rest))).map
            (true :: ·) = some (true :: rest)
          rw [ih]
          rfl

/-- The simulator expansion uses one or two finite symbols per public
bit. This linear size relation is the length component of the missing
finite transducer proof. -/
theorem encode_bitWords_length_le
    (bits : List Bool) :
    bits.length ≤
      (encode (bitWords bits)).length ∧
    (encode (bitWords bits)).length ≤
      2 * bits.length := by
  induction bits with
  | nil => simp [encode, bitWords]
  | cons b rest ih =>
      have hLength : (encode (bitWords (b :: rest))).length =
          (encodeBooleanCell b).length + (encode (bitWords rest)).length := by
        change (encodeNat (bitWord b) ++ encode (bitWords rest)).length = _
        rw [List.length_append, encodeNat_bitWord]
      rw [hLength]
      cases b <;>
        simp only [encodeBooleanCell, List.length_cons, List.length_nil] <;>
        omega

end FairDivision.FE.Hardness.HZPublicAlphabetCodec
