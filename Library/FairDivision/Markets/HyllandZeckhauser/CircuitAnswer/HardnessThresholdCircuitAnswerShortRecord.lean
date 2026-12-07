import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerTraceSemantics

/-!
# Short-record default for the uniform circuit-answer machine

Each rational coordinate consumes at least its false end marker. A
claimed coordinate count larger than the remaining Boolean input
length therefore cannot parse. This fact lets a fixed physical
program reject such metadata before allocating or scanning that many
coordinates, preserving polynomial runtime on malformed answers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerShortRecord

open HZEntryTrace HZTaggedEntryLoopRAM

/-- Every framed rational entry contains its end marker. -/
theorem framedEntryBits_nonempty
    (symbols : List (Bool ⊕ Bool)) :
    0 < (framedEntryBits symbols []).length := by
  simp [framedEntryBits]

/-- A list of framed rational entries has at least one bit per entry. -/
theorem entryCount_le_framedBits_length
    (blocks : List (List (Bool ⊕ Bool))) :
    blocks.length ≤
      (blocks.flatMap
        (fun symbols => framedEntryBits symbols [])).length := by
  induction blocks with
  | nil => simp
  | cons symbols rest ih =>
      simp only [List.length_cons, List.flatMap_cons,
        List.length_append]
      have hpositive := framedEntryBits_nonempty symbols
      omega

/-- A successful trace of `N` rational entries requires at least `N`
Boolean bits in its source word. -/
theorem decodeEntryTrace_count_le_bits_length
    (N : ℕ) (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace N bits = some trace) :
    N ≤ bits.length := by
  have hcount := decodeEntryTrace_count
    N bits trace htrace
  have hshape := decodeEntryTrace_shape
    N bits trace htrace
  have hblocks :=
    entryCount_le_framedBits_length trace.symbols
  rw [hshape]
  simp only [List.length_append]
  omega

/-- An advertised coordinate count larger than the payload is
malformed, independently of rational contents. -/
theorem decodeEntryTrace_none_of_short
    (N : ℕ) (bits : List Bool)
    (hshort : bits.length < N) :
    decodeEntryTrace N bits = none := by
  cases htrace : decodeEntryTrace N bits with
  | none => rfl
  | some trace =>
      have hbound :=
        decodeEntryTrace_count_le_bits_length
          N bits trace htrace
      omega

/-- The semantic Pure-Circuit answer function takes the empty default
when its coordinate count exceeds the entire threshold answer word. -/
theorem circuitAnswer_empty_of_short_record
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool)
    (hshort : bits.length < n + gates * 4) :
    thresholdToPureCircuitAnswerWord
      (pureCircuitBits C, bits) = [] := by
  exact CircuitAnswerTraceSemantics.circuitAnswer_empty_of_trace_none
    C bits
    (decodeEntryTrace_none_of_short
      (n + gates * 4) bits hshort)

end CircuitAnswerShortRecord
end FairDivision.FE.Hardness
