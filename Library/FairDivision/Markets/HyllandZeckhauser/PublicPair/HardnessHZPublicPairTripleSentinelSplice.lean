import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphLengthAnswerFrame
import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZBooleanPairSentinelSymbols
import Mathlib.Tactic

/-!
# Exact splice of the public source, graph, and answer segments

The total graph machine emits either the empty word or a Boolean
numeric graph word. Thus the spare `zero` symbol appears in its
three-segment output only at the two segment separators. Expanding each
separator to `encodeNat 2` yields one ordinary encoded numeric word,
with two fixed numeric sentinel cells. This supplies the concrete input
language for a later fixed word-RAM header and length packer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTripleSentinelSplice

open Lax759944.BinaryWordEncoding
open LiteralBitEmitterRAM
open HZBooleanPairSymbolDelimiter
open HZBooleanPairSentinelSymbols
open CircuitTotalGraphRAMExecution
open HZGraphLengthAnswerFrame

/-- The selected graph is always an ordinary numeric Boolean word,
even when the source circuit is rejected. -/
theorem graphOutput_is_bitWords
    (source : List Bool) :
    ∃ bits : List Bool,
      totalGraphOutputWords source = bitWords bits := by
  rcases totalGraphOutputWords_cases source with
    hEmpty | ⟨n, gates, C, _, hGraph⟩
  · exact ⟨[], by simpa [bitWords] using hEmpty⟩
  · exact ⟨thresholdGraphBits
      (thresholdGraphOfPureCircuit C), hGraph⟩

/-- No payload symbol conflicts with either graph-product delimiter. -/
theorem graphOutput_no_zero
    (source : List Bool) :
    Symbol.zero ∉
      encode (totalGraphOutputWords source) := by
  obtain ⟨bits, h⟩ := graphOutput_is_bitWords source
  rw [h]
  exact zero_not_mem_encode_bitWords bits

/-- A local finite-symbol replacement for the two segment markers. -/
def expandDelimiter : Symbol → List Symbol
  | .zero => [.separator, .zero, .one]
  | x => [x]

/-- The replacement is the identity on every Boolean numeric segment. -/
theorem expandDelimiter_boolean_segment
    (bits : List Bool) :
    (encode (bitWords bits)).flatMap expandDelimiter =
      encode (bitWords bits) := by
  induction bits with
  | nil => simp [bitWords, encode]
  | cons b rest ih =>
      cases b
      · simpa [bitWords, encode, encodeBitWord_false,
          expandDelimiter] using ih
      · simpa [bitWords, encode, encodeBitWord_true,
          expandDelimiter] using ih

/-- The same identity holds on the graph segment produced by the
total all-word circuit graph machine. -/
theorem expandDelimiter_graph_segment
    (source : List Bool) :
    (encode (totalGraphOutputWords source)).flatMap
        expandDelimiter =
      encode (totalGraphOutputWords source) := by
  obtain ⟨bits, h⟩ := graphOutput_is_bitWords source
  rw [h]
  exact expandDelimiter_boolean_segment bits

/-- The precise ordinary numeric word obtained after the two local
finite-symbol substitutions. -/
theorem triple_expand_eq_numeric_sentinels
    (source answer : List Bool) :
    (tripleSymbols source
        (totalGraphOutputWords source) answer).flatMap
        expandDelimiter =
      encode (bitWords source ++
        2 :: totalGraphOutputWords source ++
        2 :: bitWords answer) := by
  rw [show tripleSymbols source
      (totalGraphOutputWords source) answer =
      encode (bitWords source) ++ [.zero] ++
        encode (totalGraphOutputWords source) ++
        [.zero] ++ encode (bitWords answer) by rfl]
  simp only [List.flatMap_append, expandDelimiter_boolean_segment,
    expandDelimiter_graph_segment]
  simp [expandDelimiter, encode, encodeNat_two, List.append_assoc]

end HZPublicPairTripleSentinelSplice
end FairDivision.FE.Hardness
