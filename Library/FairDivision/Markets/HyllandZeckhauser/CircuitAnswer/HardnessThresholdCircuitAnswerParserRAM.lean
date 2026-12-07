import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitValueWriterRAM
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdWordRelation

/-!
# Physical parser for the threshold-answer stream

A threshold answer is a known-length sequence of the same framed
rational entries already consumed by the FE HZ price parser. We reuse
that exact entry reader to store all coordinates in a canonical
three-array representation. This module proves the accepted-record
path and identifies the parsed array with the public semantic decoder.
The all-word guard and the indexed original-wire selection follow in
separate modules.

The reader is unrolled at the public coordinate count; this local
instruction bound is not yet a uniform `FPn` program proof.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerParserRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZEntryTrace HZPriceTableRAM

/-- Read exactly the public number of threshold coordinates into a
rational array, without an allocation prefix. -/
def readThresholdCoordinates (N : ℕ) : Com :=
  readPriceEntries "circuit.coord" 0 N

/-- A successful trace of exactly `N` rational entries installs the
same rational values the public FE word parser reads. -/
theorem readThresholdCoordinates_trace_spec
    (B N : ℕ) (bits : List Bool)
    (trace : EntryTrace)
    (htrace : decodeEntryTrace N bits = some trace)
    (hrest : trace.rest = [])
    (hB : 2 ^ (bits.length + 1) < B)
    (hN : N < B) :
    let decoded := trace.symbols.map decodeRationalSymbolsDirect
    Spec B
      (fun σ =>
        Represents "circuit.coord" (List.replicate N 0) σ ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (readThresholdCoordinates N)
      (fun σ τ =>
        Represents "circuit.coord" decoded τ ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (priceEntriesBudget trace.symbols) := by
  dsimp only
  have hcount : trace.symbols.length = N :=
    decodeEntryTrace_count N bits trace htrace
  have hshape : bits = entryBlocksBits trace.symbols := by
    have h := decodeEntryTrace_shape N bits trace htrace
    simpa [entryBlocksBits, hrest] using h
  have hwordB :
      2 ^ ((entryBlocksBits trace.symbols ++ []).length + 1) < B := by
    simpa [hshape] using hB
  have harrayB : (List.replicate N (0 : ℚ)).length < B := by
    simpa using hN
  have hspace : 0 + trace.symbols.length ≤
      (List.replicate N (0 : ℚ)).length := by
    simp [hcount]
  have hspec := readPriceEntries_spec
    B 0 "circuit.coord" (List.replicate N 0)
    trace.symbols [] hwordB harrayB hspace
  intro σ ⟨hrep, hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨τ, hrun, hstored, hinpτ,
    hremainingτ, hvalidτ, houtτ⟩ :=
    hspec σ ⟨hrep,
      by simpa [hshape] using hinp,
      by simpa [hshape] using hremaining,
      hvalid, hbounded⟩
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, houtτ⟩
  · simpa [readThresholdCoordinates, hcount] using hrun
  · have hdecoded : (trace.symbols.map decodeRationalSymbolsDirect).length = N := by
      simpa only [List.length_map] using hcount
    have hfill : overwritePrices (List.replicate N 0) 0 (trace.symbols.map decodeRationalSymbolsDirect) =
        trace.symbols.map decodeRationalSymbolsDirect := by
      rw [← hdecoded]
      exact overwritePrices_zeroArray _
    simpa only [hfill] using hstored
  · simpa [bitWords] using hinpτ
  · simpa [bitWords] using hremainingτ
  · exact hvalidτ

/-- The public semantic threshold-answer parser and the trace reader
produce the same indexed rational coordinates on a complete record. -/
theorem decodeThresholdAnswerPrefix_of_trace
    (N : ℕ) (bits : List Bool) (trace : EntryTrace)
    (htrace : decodeEntryTrace N bits = some trace)
    (hrest : trace.rest = []) :
    decodeThresholdAnswerPrefix N bits =
      some ((fun v : Fin N =>
        (trace.symbols.map decodeRationalSymbolsDirect).getD
          v.val 0), []) := by
  have herase := decodeEntryTrace_erase N bits
  rw [htrace] at herase
  have hentries :
      FairDivision.FE.decodeRationalEntries N bits =
        some (trace.symbols.map decodeRationalSymbolsDirect,
          trace.rest) := by
    simpa using herase.symm
  simp [decodeThresholdAnswerPrefix, hentries, hrest]


/-- The direct arithmetic parser recovers a canonically encoded rational
symbol block exactly. -/
theorem decodeRationalSymbolsDirect_encode (q : ℚ) :
    decodeRationalSymbolsDirect
      (FairDivision.FE.rationalBinaryEncoding.encode q) = q := by
  have h := rationalBinaryEncoding_decode_direct
    (FairDivision.FE.rationalBinaryEncoding.encode q)
  rw [FairDivision.FE.rationalBinaryEncoding.decode_encode] at h
  exact Option.some.inj h.symm

/-- Canonical known-length threshold answers have an exact accepted
symbol trace, with no trailing data. -/
theorem decodeEntryTrace_canonical
    (entries : List ℚ) (tail : List Bool) :
    decodeEntryTrace entries.length
      (FairDivision.FE.rationalEntriesBits entries ++ tail) =
      some ⟨entries.map
        FairDivision.FE.rationalBinaryEncoding.encode, tail⟩ := by
  induction entries generalizing tail with
  | nil =>
      simp [decodeEntryTrace,
        FairDivision.FE.rationalEntriesBits]
  | cons q rest ih =>
      have htail := ih tail
      simp only [FairDivision.FE.rationalEntriesBits] at htail
      simp [decodeEntryTrace,
        FairDivision.FE.rationalEntriesBits,
        FairDivision.FE.rationalEntryBits,
        FairDivision.FE.parseRationalEntryPrefix_symbols,
        htail, List.append_assoc]

/-- The accepted trace of a public threshold-answer word decodes to its
original rational coordinate list. -/
theorem canonicalTrace_decodedEntries
    {N : ℕ} (z : Fin N → ℚ) :
    ((List.ofFn z).map
      FairDivision.FE.rationalBinaryEncoding.encode).map
        decodeRationalSymbolsDirect = List.ofFn z := by
  simp only [List.map_ofFn]
  congr 1
  funext i
  exact decodeRationalSymbolsDirect_encode (z i)

end CircuitAnswerParserRAM
end FairDivision.FE.Hardness
