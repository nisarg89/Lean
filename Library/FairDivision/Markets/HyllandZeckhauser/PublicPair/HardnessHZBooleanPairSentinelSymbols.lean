import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSymbolDelimiter
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicFrameSentinelTM2
import Mathlib.Tactic

/-!
# The public pair sentinel in the finite word alphabet

The fixed public frame packer writes the numeric cell `2` between the
source and answer Boolean words. Its pinned encoding is exactly the
three symbols `separator, zero, one`. Neither Boolean segment contains
`zero`, so the first such symbol locates the sentinel for every pair,
including malformed source circuits and HZ answers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBooleanPairSentinelSymbols

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZBooleanPairSymbolDelimiter

/-- The numeric sentinel has one and only one spare `zero` symbol. -/
theorem encodeNat_two :
    encodeNat 2 = [.separator, .zero, .one] := by
  decide

/-- Exact finite tape emitted by the sentinel RAM-to-TM stage. -/
theorem encode_sentinel_pair
    (source answer : List Bool) :
    encode (bitWords source ++ 2 :: bitWords answer) =
      encode (bitWords source) ++
        [.separator, .zero, .one] ++
          encode (bitWords answer) := by
  simp [encode, encodeNat_two, List.flatMap_append,
    List.append_assoc]

/-- The source prefix, including the first symbol of the numeric
sentinel, has no `zero`; the fixed stack scan therefore reaches the
intended delimiter and no earlier cell. -/
theorem no_zero_before_sentinel
    (source : List Bool) :
    Symbol.zero ∉
      encode (bitWords source) ++ [.separator] := by
  simp [zero_not_mem_encode_bitWords source]

/-- Removing the preceding separator and following one recovers the
same two raw Boolean encodings used by the graph-product routine. -/
theorem sentinel_pair_segments
    (source answer : List Bool) :
    firstSegment
      (encode (bitWords source ++ 2 :: bitWords answer)) =
        encode (bitWords source) ++ [.separator] ∧
    afterFirstDelimiter
      (encode (bitWords source ++ 2 :: bitWords answer)) =
        .one :: encode (bitWords answer) := by
  have htape : encode (bitWords source) ++ [.separator, .zero, .one] ++ encode (bitWords answer) =
      (encode (bitWords source) ++ [.separator]) ++ .zero :: .one :: encode (bitWords answer) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [encode_sentinel_pair, htape]
  constructor
  · exact takeWhile_append_delimiter
        (encode (bitWords source) ++ [.separator])
        (.one :: encode (bitWords answer))
        (no_zero_before_sentinel source)
  · exact dropWhile_append_delimiter
        (encode (bitWords source) ++ [.separator])
        (.one :: encode (bitWords answer))
        (no_zero_before_sentinel source)

end HZBooleanPairSentinelSymbols
end FairDivision.FE.Hardness
