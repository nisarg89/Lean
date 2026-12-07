import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceEntryRAM

/-!
# Guarded price-entry finalization

The parser first reads a tagged rational entry, then checks its validity.
Only a complete entry passes to this command, which finalizes the two
Mathlib-compatible binary tracks, normalizes the rational and stores one
canonical price. This separation lets the whole-record machine stop before
any arithmetic on a malformed entry.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZGuardedPriceEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM HZTaggedEntryLoopRAM
open HZBinaryTrackUpdateRAM HZBinaryTrackFinishRAM HZDecodedFractionRAM
open HZPriceEntryRAM

/-- Complete the two scanned binary tracks and store one canonical price. -/
def finishAndStorePrice (a : String) : Com :=
  .seq finishRationalTracks
    (canonicalizeAndStorePrice a)

/-- A validated tagged entry is finalized and stored with the exact public
rational semantics and imported Euclidean normalization allowance. -/
theorem finishAndStorePrice_spec
    (B i : ℕ) (a : String) (prices : List ℚ)
    (symbols : List (Bool ⊕ Bool))
    (hi : i < prices.length) (hiB : i < B)
    (hB : 2 < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    let q := decodeRationalSymbolsDirect symbols
    Spec B
      (fun σ =>
        Represents a prices σ ∧
        σ.vars "vec.i" = i ∧
        RepresentsTrack "hz.num"
          (rationalTrackState symbols).numerator σ ∧
        RepresentsTrack "hz.den"
          (rationalTrackState symbols).denominator σ)
      (finishAndStorePrice a)
      (fun σ τ =>
        Represents a (prices.set i q) τ ∧
        τ.inp = σ.inp ∧
        τ.vars "input.remaining" =
          σ.vars "input.remaining" ∧
        τ.vars "input.valid" = σ.vars "input.valid" ∧
        τ.out = σ.out)
      (36 * (entryDenominatorCode symbols).size + 69) := by
  dsimp
  intro σ ⟨hrep, hindex, hnum, hden⟩
  have hlast : TrackFits B
      (rationalTrackState symbols) := by
    have h := emptyTracks_allPrefixesFit B symbols
      htracksB symbols [] (by simp)
    simpa [rationalTrackState] using h
  obtain ⟨υ, hfinish, hnumυ, hdenυ,
    hinpυ, houtυ⟩ :=
    finishRationalTracks_spec B symbols
      (by omega) ⟨hlast.2.2.1, hlast.2.2.2⟩
      σ ⟨hnum, hden⟩
  have hrepυ : Represents a prices υ := by
    have harr : υ.arrs = σ.arrs :=
      hfinish.frame_arrs_eqOn (by decide)
    simpa [Represents, harr] using hrep
  have hindexυ : υ.vars "vec.i" = i := by
    rw [hfinish.frame_var "vec.i" (by decide)]
    exact hindex
  have hcodes := entryCode_bounded
    B symbols htracksB
  obtain ⟨τ, hstore, hstored⟩ :=
    canonicalizeAndStorePrice_spec B
      (entryNumeratorCode symbols)
      (entryDenominatorCode symbols)
      i a prices hi hB hcodes.1 hcodes.2 hiB
      υ ⟨hrepυ, hindexυ, hnumυ, hdenυ⟩
  have hq :
      mkRat
        (Equiv.intEquivNat.symm
          (entryNumeratorCode symbols))
        (entryDenominatorCode symbols) =
      decodeRationalSymbolsDirect symbols := rfl
  refine ⟨τ, ?_, by simpa [hq] using hstored,
    ?_, ?_, ?_, ?_⟩
  · exact (hfinish.seq hstore).mono
      (K' := 36 * (entryDenominatorCode symbols).size + 69) (by omega)
  · rw [hstore.frame_inp (by
      simp [canonicalizeAndStorePrice, storeReduced, Com.reads] <;> decide), hinpυ]
  · rw [hstore.frame_var "input.remaining" (by
        simp [canonicalizeAndStorePrice, storeReduced, Com.wvars] <;> decide),
      hfinish.frame_var "input.remaining" (by decide)]
  · rw [hstore.frame_var "input.valid" (by
        simp [canonicalizeAndStorePrice, storeReduced, Com.wvars] <;> decide),
      hfinish.frame_var "input.valid" (by decide)]
  · rw [hstore.out_eq (by
      simp [canonicalizeAndStorePrice, storeReduced, Com.NoWrite] <;> decide), houtυ]

end HZGuardedPriceEntryRAM
end FairDivision.FE.Hardness
