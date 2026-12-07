import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerGuardedParserRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecodedFractionRAM

/-!
# Bit-size bound for arbitrary accepted threshold-answer entries

Even noncanonical tagged rational entries are decoded by the same
arithmetic program as FE HZ prices. Every numerator and denominator
track is bounded by the complete answer word's bit length. This lemma
supplies the common exact-rational height for the physical circuit
answer classifier after a successful guarded parse.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerTraceHeight

open HZEntryTrace HZPriceTableRAM HZPriceEntryRAM HZDecodedFractionRAM
open Lax109476Proofs.RationalArithmeticBounds

private theorem entrySymbolLength_le_blocks
    (blocks : List (List (Bool ⊕ Bool)))
    (symbols : List (Bool ⊕ Bool))
    (hmem : symbols ∈ blocks) :
    symbols.length ≤ (entryBlocksBits blocks).length := by
  induction blocks with
  | nil => simp at hmem
  | cons head rest ih =>
      rcases List.mem_cons.mp hmem with hhead | hrest
      · subst symbols
        have hlen := framedEntryBits_length head []
        simp only [entryBlocksBits, List.flatMap_cons,
          List.length_append] at *
        omega
      · have htail := ih hrest
        simp only [entryBlocksBits, List.flatMap_cons,
          List.length_append] at *
        omega

/-- Every rational decoded from a successful known-length threshold
answer record has height at most `2^(answer length+1)`. -/
theorem acceptedThresholdTrace_height
    (N : ℕ) (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace N bits = some trace) :
    ∀ q ∈ trace.symbols.map decodeRationalSymbolsDirect,
      Height q (2 ^ (bits.length + 1)) := by
  have hshape := decodeEntryTrace_shape N bits trace htrace
  have hblocks :
      (entryBlocksBits trace.symbols).length ≤ bits.length := by
    rw [hshape]
    simp [entryBlocksBits, List.length_append]
  intro q hq
  obtain ⟨symbols, hmem, rfl⟩ := List.mem_map.mp hq
  have hsymbols : symbols.length ≤ bits.length :=
    (entrySymbolLength_le_blocks trace.symbols symbols hmem).trans
      hblocks
  have hleftLen :=
    HZTaggedEntryLoopRAM.filterLeft_length_le symbols
  have hrightLen :=
    HZTaggedEntryLoopRAM.filterRight_length_le symbols
  have hleftCode := decodeNaturalBits_lt_pow
    (symbols.filterMap Sum.getLeft?)
  have hrightCode := decodeNaturalBits_lt_pow
    (symbols.filterMap Sum.getRight?)
  have hleftPow := Nat.pow_le_pow_right
    (by decide : 0 < 2)
    (show (symbols.filterMap Sum.getLeft?).length + 1 ≤
      bits.length + 1 by omega)
  have hrightPow := Nat.pow_le_pow_right
    (by decide : 0 < 2)
    (show (symbols.filterMap Sum.getRight?).length + 1 ≤
      bits.length + 1 by omega)
  have hn : entryNumeratorCode symbols ≤
      2 ^ (bits.length + 1) :=
    (Nat.le_of_lt hleftCode).trans hleftPow
  have hd : entryDenominatorCode symbols ≤
      2 ^ (bits.length + 1) :=
    (Nat.le_of_lt hrightCode).trans hrightPow
  have hM : 1 ≤ 2 ^ (bits.length + 1) := Nat.one_le_two_pow
  simpa [decodeRationalSymbolsDirect,
    entryNumeratorCode, entryDenominatorCode] using
    decodedRational_height
      (entryNumeratorCode symbols)
      (entryDenominatorCode symbols)
      (2 ^ (bits.length + 1)) hn hd hM

end CircuitAnswerTraceHeight
end FairDivision.FE.Hardness
