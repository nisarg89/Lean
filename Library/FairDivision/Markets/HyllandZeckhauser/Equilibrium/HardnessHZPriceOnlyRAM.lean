import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAllocationSkipRAM

/-!
# Accepted HZ answer word to a canonical price vector in RAM

The first pass validates and discards exactly `A²` rational allocation
entries. The second pass parses and stores exactly `A` prices in canonical
rational arrays. The accepted-word theorem below links that machine to the
public price-only parser. It assumes the three price arrays already have
length `A` and are zeroed, and that the input length and validity counters
have been initialized. An all-word/default-answer wrapper and the machine
initialization are separate stages.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPriceOnlyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open HZEntryTrace HZPriceTableRAM HZAllocationSkipRAM
open HZPriceEntryRAM HZDecodedFractionRAM
open Lax109476Proofs.RationalArithmeticBounds

/-- The two passes have public counts depending only on the market size. -/
def readHZPricesOnly (a : String) (A : ℕ) : Com :=
  .seq (skipHZAllocationEntries (A * A))
    (readPriceEntries a 0 A)

private theorem entryBlocksBits_length_ge
    (symbols : List (List (Bool ⊕ Bool))) :
    symbols.length ≤ (entryBlocksBits symbols).length := by
  induction symbols with
  | nil => simp [entryBlocksBits]
  | cons head rest ih =>
      simp only [entryBlocksBits, List.flatMap_cons,
        List.length_append, List.length_cons]
      have hblock := framedEntryBits_length head []
      simp only [entryBlocksBits] at ih
      omega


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
        simp only [entryBlocksBits,
          List.flatMap_cons, List.length_append]
        omega
      · have htail := ih hrest
        simp only [entryBlocksBits] at htail
        simp only [entryBlocksBits,
          List.flatMap_cons, List.length_append]
        omega

/-- Every price decoded from an accepted HZ answer word has rational
height at most `2 ^ (bits.length + 1)`. Its binary size is therefore linear
in the actual answer-word length, even for noncanonical tagged tracks. -/
theorem acceptedPriceTrace_height
    (A : ℕ) (bits : List Bool)
    (trace : PriceTrace)
    (htrace : decodeHZPriceTrace A bits = some trace) :
    ∀ q ∈ trace.priceSymbols.map
        decodeRationalSymbolsDirect,
      Height q (2 ^ (bits.length + 1)) := by
  obtain ⟨hshape, _, _⟩ :=
    decodeHZPriceTrace_shape A bits trace htrace
  have hpriceLen :
      (entryBlocksBits trace.priceSymbols).length ≤
        bits.length := by
    rw [hshape]
    simp [entryBlocksBits, List.length_append]
  intro q hq
  obtain ⟨symbols, hmem, rfl⟩ :=
    List.mem_map.mp hq
  have hsymbols : symbols.length ≤ bits.length :=
    (entrySymbolLength_le_blocks
      trace.priceSymbols symbols hmem).trans hpriceLen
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
      2 ^ (bits.length + 1) := by
    exact (Nat.le_of_lt hleftCode).trans hleftPow
  have hd : entryDenominatorCode symbols ≤
      2 ^ (bits.length + 1) := by
    exact (Nat.le_of_lt hrightCode).trans hrightPow
  have hM : 1 ≤ 2 ^ (bits.length + 1) := Nat.one_le_two_pow
  simpa [decodeRationalSymbolsDirect,
    entryNumeratorCode, entryDenominatorCode] using
    decodedRational_height
      (entryNumeratorCode symbols)
      (entryDenominatorCode symbols)
      (2 ^ (bits.length + 1)) hn hd hM

/-- On an accepted complete answer word, the RAM program produces exactly
the `A` public rational prices, in their canonical three-array encoding. -/
theorem readHZPricesOnly_spec
    (B A : ℕ) (a : String) (bits : List Bool)
    (trace : PriceTrace)
    (htrace : decodeHZPriceTrace A bits = some trace)
    (hB : 2 ^ (bits.length + 1) < B) :
    let prices :=
      trace.priceSymbols.map decodeRationalSymbolsDirect
    Spec B
      (fun σ =>
        Represents a (List.replicate A 0) σ ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (readHZPricesOnly a A)
      (fun σ τ =>
        Represents a prices τ ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (allocationSkipBudget trace.allocationSymbols +
        priceEntriesBudget trace.priceSymbols) := by
  dsimp
  intro σ ⟨hrep, hinp, hremaining,
    hvalid, hbounded⟩
  obtain ⟨hshape, hallocCount,
    hpriceCount⟩ :=
    decodeHZPriceTrace_shape A bits trace htrace
  let allocBits := entryBlocksBits trace.allocationSymbols
  let priceBits := entryBlocksBits trace.priceSymbols
  have hwhole : bits = allocBits ++ priceBits := by
    simpa [allocBits, priceBits,
      entryBlocksBits] using hshape
  have hwordB :
      2 ^ ((allocBits ++ priceBits).length + 1) < B := by
    simpa [hwhole] using hB
  obtain ⟨υ, hskip, hinpυ, hremainingυ,
    hvalidυ, harrυ, houtυ⟩ :=
    skipHZAllocationEntries_spec B
      trace.allocationSymbols priceBits
      (by simpa [allocBits] using hwordB)
      σ ⟨by simpa [hwhole, allocBits, priceBits]
              using hinp,
        by simpa [hwhole, allocBits, priceBits]
              using hremaining,
        hvalid, hbounded⟩
  have hpriceLen : priceBits.length ≤ bits.length := by
    rw [hwhole]
    simp [List.length_append]
  have hpriceWordB :
      2 ^ ((priceBits ++ []).length + 1) < B := by
    rw [List.append_nil]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.add_le_add_right hpriceLen 1)).trans_lt hB
  have hpriceCountBound : A ≤ priceBits.length := by
    rw [← hpriceCount]
    exact entryBlocksBits_length_ge
      trace.priceSymbols
  have hwordLengthB : bits.length < B :=
    (Nat.lt_two_pow_self (n := _)).trans
      ((Nat.pow_le_pow_right (by decide)
        (Nat.le_succ _)).trans_lt hB)
  have harrayB : (List.replicate A (0 : ℚ)).length < B := by
    simp
    omega
  have hrepυ : Represents a (List.replicate A 0) υ := by
    simpa [Represents, harrυ] using hrep
  obtain ⟨τ, hprices, hpricesRep,
    hinpτ, hremainingτ, hvalidτ,
    houtτ⟩ :=
    readPriceEntries_spec B 0 a
      (List.replicate A 0)
      trace.priceSymbols []
      (by simpa [priceBits] using hpriceWordB)
      harrayB
      (by simpa [hpriceCount] using
        (Nat.le_refl A))
      υ ⟨hrepυ,
        by simpa [priceBits] using hinpυ,
        by simpa [priceBits] using hremainingυ,
        hvalidυ, hskip.inpBounded hbounded⟩
  have hdecodedLength :
      (trace.priceSymbols.map
        decodeRationalSymbolsDirect).length = A := by
    simpa using hpriceCount
  have hfinalRep : Represents a
      (trace.priceSymbols.map
        decodeRationalSymbolsDirect) τ := by
    rw [← hdecodedLength, overwritePrices_zeroArray] at hpricesRep
    exact hpricesRep
  have hrun : Run B (readHZPricesOnly a A) σ τ
      (allocationSkipBudget trace.allocationSymbols +
        priceEntriesBudget trace.priceSymbols) := by
    simpa [readHZPricesOnly, hallocCount,
      hpriceCount] using hskip.seq hprices
  refine ⟨τ, hrun, hfinalRep, ?_, ?_,
    hvalidτ, ?_⟩
  · simpa only [bitWords, List.map_nil] using hinpτ
  · simpa only [bitWords, List.map_nil, List.length_nil] using hremainingτ
  · rw [houtτ, houtυ]

/-- Semantic identification of the same output list with the public
price-only answer parser. -/
theorem acceptedPriceTrace_publicParser
    (A : ℕ) (bits : List Bool)
    (trace : PriceTrace)
    (h : decodeHZPriceTrace A bits = some trace) :
    decodeHZPricesOnly A bits =
      some (fun g =>
        (trace.priceSymbols.map
          decodeRationalSymbolsDirect).getD g.val 0) := by
  have herase := decodeHZPriceTrace_erase A bits
  rw [h] at herase
  exact herase.symm

end HZPriceOnlyRAM
end FairDivision.FE.Hardness
