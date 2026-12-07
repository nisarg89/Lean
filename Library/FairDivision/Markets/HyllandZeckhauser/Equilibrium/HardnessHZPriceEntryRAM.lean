import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZDecodedFractionRAM

/-!
# One accepted HZ price entry: bitstream to canonical array cell

This composes the arbitrary tagged-symbol reader, Mathlib-compatible binary
track finalizers, inverse zigzag preparation, rational normalization, and
three-array store. The allocation entries can use the same reader and
simply omit the store. The theorem states the exact decoded rational for
arbitrary accepted symbol strings, including interleaved tags and a zero
denominator.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPriceEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open HZTaggedEntryLoopRAM HZTaggedSymbolInputRAM
open HZBinaryTrackFinishRAM HZDecodedFractionRAM

/-- Parse, decode, normalize, and store one price at `vec.i`. -/
def readAndStorePrice (a : String) : Com :=
  .seq readRationalEntrySymbols
    (.seq finishRationalTracks
      (canonicalizeAndStorePrice a))

/-- The exact natural values of the numerator and denominator tracks. -/
def entryNumeratorCode (symbols : List (Bool ⊕ Bool)) : ℕ :=
  decodeNaturalBits (symbols.filterMap Sum.getLeft?)

def entryDenominatorCode (symbols : List (Bool ⊕ Bool)) : ℕ :=
  decodeNaturalBits (symbols.filterMap Sum.getRight?)

theorem entryCode_bounded
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (hB : 2 ^ (symbols.length + 1) < B) :
    entryNumeratorCode symbols < B ∧
    entryDenominatorCode symbols < B := by
  have hleftLen :=
    HZTaggedEntryLoopRAM.filterLeft_length_le symbols
  have hrightLen :=
    HZTaggedEntryLoopRAM.filterRight_length_le symbols
  have hleft := decodeNaturalBits_lt_pow
    (symbols.filterMap Sum.getLeft?)
  have hright := decodeNaturalBits_lt_pow
    (symbols.filterMap Sum.getRight?)
  have hleftPow :
      2 ^ ((symbols.filterMap Sum.getLeft?).length + 1) ≤
        2 ^ (symbols.length + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hrightPow :
      2 ^ ((symbols.filterMap Sum.getRight?).length + 1) ≤
        2 ^ (symbols.length + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨(lt_of_lt_of_le hleft hleftPow).trans hB,
    (lt_of_lt_of_le hright hrightPow).trans hB⟩

/-- A complete accepted price entry costs linearly in its tagged-symbol
count plus the imported Euclidean normalization cost. Its price value is
the same as the public FE rational-entry parser. -/
theorem readAndStorePrice_spec
    (B i : ℕ) (a : String) (prices : List ℚ)
    (symbols : List (Bool ⊕ Bool)) (tail : List Bool)
    (hi : i < prices.length) (hiB : i < B)
    (hB : 2 < B)
    (hentryB :
      (bitWords (framedEntryBits symbols tail)).length < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    let q := decodeRationalSymbolsDirect symbols
    Spec B
      (fun σ =>
        Represents a prices σ ∧
        σ.vars "vec.i" = i ∧
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (readAndStorePrice a)
      (fun σ τ =>
        Represents a (prices.set i q) τ ∧
        τ.vars "vec.i" = i ∧
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.out = σ.out)
      (100 * symbols.length +
        36 * (entryDenominatorCode symbols).size + 99) := by
  dsimp
  intro σ ⟨hrep, hindex, hinp, hremaining,
    hvalid, hbounded⟩
  obtain ⟨υ, hread, hinpυ, hremainingυ,
    hvalidυ, hnumυ, hdenυ, houtυ⟩ :=
    readRationalEntrySymbols_spec B symbols tail
      hB hentryB htracksB σ
      ⟨hinp, hremaining, hvalid, hbounded⟩
  have hlast : TrackFits B
      (rationalTrackState symbols) := by
    have h := emptyTracks_allPrefixesFit B symbols
      htracksB symbols [] (by simp)
    simpa [rationalTrackState] using h
  obtain ⟨θ, hfinish, hnumθ, hdenθ,
    hinpθ, houtθ⟩ :=
    finishRationalTracks_spec B symbols
      (by omega) ⟨hlast.2.2.1, hlast.2.2.2⟩
      υ ⟨hnumυ, hdenυ⟩
  have harrRead : υ.arrs = σ.arrs :=
    hread.frame_arrs_eqOn (by decide)
  have harrFinish : θ.arrs = υ.arrs :=
    hfinish.frame_arrs_eqOn (by decide)
  have hrepθ : Represents a prices θ := by
    simpa [Represents, harrFinish, harrRead] using hrep
  have hindexθ : θ.vars "vec.i" = i := by
    rw [hfinish.frame_var "vec.i" (by decide),
      hread.frame_var "vec.i" (by decide)]
    exact hindex
  have hcodes := entryCode_bounded B symbols htracksB
  obtain ⟨τ, hstore, hstored⟩ :=
    canonicalizeAndStorePrice_spec B
      (entryNumeratorCode symbols)
      (entryDenominatorCode symbols) i a prices
      hi hB hcodes.1 hcodes.2 hiB
      θ ⟨hrepθ, hindexθ, hnumθ, hdenθ⟩
  have hq :
      mkRat
        (Equiv.intEquivNat.symm
          (entryNumeratorCode symbols))
        (entryDenominatorCode symbols) =
      decodeRationalSymbolsDirect symbols := rfl
  have hindexτ : τ.vars "vec.i" = i := by
    rw [hstore.frame_var "vec.i" (by
      simp [canonicalizeAndStorePrice, storeReduced, Com.wvars] <;> decide)]
    exact hindexθ
  have hinpτ : τ.inp = bitWords tail := by
    rw [hstore.frame_inp (by
      simp [canonicalizeAndStorePrice, storeReduced, Com.reads] <;> decide), hinpθ, hinpυ]
  have hremainingτ : τ.vars "input.remaining" =
      (bitWords tail).length := by
    rw [hstore.frame_var "input.remaining" (by
        simp [canonicalizeAndStorePrice, storeReduced, Com.wvars] <;> decide),
      hfinish.frame_var "input.remaining" (by decide)]
    exact hremainingυ
  have hvalidτ : τ.vars "input.valid" = 1 := by
    rw [hstore.frame_var "input.valid" (by
        simp [canonicalizeAndStorePrice, storeReduced, Com.wvars] <;> decide),
      hfinish.frame_var "input.valid" (by decide)]
    exact hvalidυ
  have houtτ : τ.out = σ.out := by
    rw [hstore.out_eq (by
      simp [canonicalizeAndStorePrice, storeReduced, Com.NoWrite] <;> decide), houtθ, houtυ]
  refine ⟨τ, ?_, ?_, hindexτ, hinpτ,
    hremainingτ, hvalidτ, houtτ⟩
  · exact (hread.seq (hfinish.seq hstore)).mono
      (K' := 100 * symbols.length +
        36 * (entryDenominatorCode symbols).size + 99) (by omega)
  · simpa [hq] using hstored

end HZPriceEntryRAM
end FairDivision.FE.Hardness
