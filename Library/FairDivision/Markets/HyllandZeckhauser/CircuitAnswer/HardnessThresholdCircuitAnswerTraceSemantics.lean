import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitTraceHeight
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitVertexLoopRAM

/-!
# All-word semantic cases for the circuit-answer record parser

The total threshold-to-Pure-Circuit answer map returns the empty word
on an incomplete rational entry or a trailing suffix. On a complete
record, it uses precisely the coordinate function reconstructed by the
guarded physical parser. These cases are the semantic bridge for the
final guarded machine theorem.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerTraceSemantics

open HZEntryTrace CircuitVertexLoopRAM

/-- The trace parser and the public threshold-answer parser agree on
both the rational coordinates and the remaining suffix. -/
theorem decodeThresholdAnswerPrefix_eq_trace
    (N : ℕ) (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace N bits = some trace) :
    decodeThresholdAnswerPrefix N bits =
      some ((fun v : Fin N =>
        (trace.symbols.map decodeRationalSymbolsDirect).getD
          v.val 0), trace.rest) := by
  have herase := decodeEntryTrace_erase N bits
  rw [htrace] at herase
  have hentries :
      FairDivision.FE.decodeRationalEntries N bits =
        some (trace.symbols.map decodeRationalSymbolsDirect,
          trace.rest) := by
    simpa using herase.symm
  simp [decodeThresholdAnswerPrefix, hentries]

/-- An incomplete threshold answer gives the empty Pure-Circuit
answer word for any canonical source circuit. -/
theorem circuitAnswer_empty_of_trace_none
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool)
    (hbad : decodeEntryTrace (n + gates * 4) bits = none) :
    thresholdToPureCircuitAnswerWord
      (pureCircuitBits C, bits) = [] := by
  have herase := decodeEntryTrace_erase
    (n + gates * 4) bits
  rw [hbad] at herase
  have hentries :
      FairDivision.FE.decodeRationalEntries
        (n + gates * 4) bits = none := by
    simpa using herase.symm
  simp [thresholdToPureCircuitAnswerWord,
    decodePureCircuitWord_roundtrip,
    decodeThresholdAnswerPrefix, hentries]

/-- A complete rational prefix with extra trailing bits likewise gives
the empty Pure-Circuit answer word. -/
theorem circuitAnswer_empty_of_trace_tail
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace
      (n + gates * 4) bits = some trace)
    (htail : trace.rest ≠ []) :
    thresholdToPureCircuitAnswerWord
      (pureCircuitBits C, bits) = [] := by
  have hprefix := decodeThresholdAnswerPrefix_eq_trace
    (n + gates * 4) bits trace htrace
  cases hrest : trace.rest with
  | nil => exact False.elim (htail hrest)
  | cons b rest =>
      simp [thresholdToPureCircuitAnswerWord,
        decodePureCircuitWord_roundtrip,
        hprefix, hrest]

/-- On a complete threshold answer, the public circuit decoder equals
the assignment written by the physical original-wire loop. -/
theorem circuitAnswer_of_complete_trace
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace
      (n + gates * 4) bits = some trace)
    (hrest : trace.rest = []) :
    let decoded := trace.symbols.map decodeRationalSymbolsDirect
    let z : Fin (n + gates * 4) → ℚ :=
      fun v => decoded.getD v.val 0
    thresholdToPureCircuitAnswerWord
      (pureCircuitBits C, bits) =
      pureAssignmentBits n (decodedWireValues z) := by
  dsimp only
  have hprefix := decodeThresholdAnswerPrefix_eq_trace
    (n + gates * 4) bits trace htrace
  rw [hrest] at hprefix
  simp only [thresholdToPureCircuitAnswerWord,
    decodePureCircuitWord_roundtrip, hprefix] <;> rfl

end CircuitAnswerTraceSemantics
end FairDivision.FE.Hardness
