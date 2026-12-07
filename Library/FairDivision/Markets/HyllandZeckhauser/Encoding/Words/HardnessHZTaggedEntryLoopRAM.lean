import ArithmeticPrograms.Rational.RationalEntryFraming
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZTaggedSymbolInputRAM

/-!
# Complete tagged-symbol input loop for one HZ rational entry

The source parser accepts arbitrary interleavings of numerator and denominator
symbols. This module follows the exact order of the input word. The loop
invariant records both forward binary tracks, the unconsumed bit suffix, the
remaining-length counter, and the input-valid flag. Each loop iteration reads
one tag/payload pair and then the next marker. No build has been run.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZTaggedEntryLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZBinaryTrackUpdateRAM HZTaggedSymbolInputRAM
open LiteralBitEmitterRAM

/-- The bits left after the leading marker has already been read. -/
def pendingEntryBits : List (Bool ⊕ Bool) → List Bool → List Bool
  | [], tail => tail
  | .inl b :: rest, tail =>
      false :: b :: framedEntryBits rest tail
  | .inr b :: rest, tail =>
      true :: b :: framedEntryBits rest tail

/-- The marker register at the entry to the while loop. -/
def markerWord (symbols : List (Bool ⊕ Bool)) : ℕ :=
  if symbols = [] then 0 else 1

/-- The tag of a rational-product symbol. -/
def symbolTag : Bool ⊕ Bool → Bool
  | .inl _ => false
  | .inr _ => true

/-- The payload bit of a rational-product symbol. -/
def symbolPayload : Bool ⊕ Bool → Bool
  | .inl b | .inr b => b

private theorem taggedSymbol_of_symbol (s : Bool ⊕ Bool) :
    taggedSymbol (symbolTag s) (symbolPayload s) = s := by
  cases s <;> rfl

private theorem pending_cons (s : Bool ⊕ Bool)
    (rest : List (Bool ⊕ Bool)) (tail : List Bool) :
    pendingEntryBits (s :: rest) tail =
      symbolTag s :: symbolPayload s ::
        framedEntryBits rest tail := by
  cases s <;> rfl

private theorem framed_head (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) :
    (bitWords (framedEntryBits symbols tail)).headD 0 =
      markerWord symbols := by
  cases symbols with
  | nil => simp [framedEntryBits, markerWord, bitWords, bitWord]
  | cons s rest =>
      cases s <;>
        simp [framedEntryBits, markerWord,
          FairDivision.FE.rationalSymbolBits,
          bitWords, bitWord]

private theorem framed_tail (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) :
    (bitWords (framedEntryBits symbols tail)).tail =
      bitWords (pendingEntryBits symbols tail) := by
  cases symbols with
  | nil => simp [framedEntryBits, pendingEntryBits, bitWords]
  | cons s rest =>
      cases s <;>
        simp [framedEntryBits, pendingEntryBits,
          FairDivision.FE.rationalSymbolBits, bitWords]

private theorem framed_length (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) :
    (bitWords (framedEntryBits symbols tail)).length =
      (bitWords (pendingEntryBits symbols tail)).length + 1 := by
  cases symbols with
  | nil => simp [framedEntryBits, pendingEntryBits, bitWords]
  | cons s rest =>
      cases s <;>
        simp [framedEntryBits, pendingEntryBits,
          FairDivision.FE.rationalSymbolBits, bitWords]

/-- All four registers in both tracks fit throughout a given symbol scan.
The fit hypothesis is deliberately stated for every prefix, so it is stable
under taking the tail of the stream in the inductive loop proof. -/
def TrackFits (B : ℕ) (st : RationalTrackState) : Prop :=
  2 * st.numerator.place < B ∧
  2 * st.denominator.place < B ∧
  st.numerator.value + st.numerator.place < B ∧
  st.denominator.value + st.denominator.place < B

def AllPrefixesFit (B : ℕ) (start : RationalTrackState)
    (symbols : List (Bool ⊕ Bool)) : Prop :=
  ∀ «prefix» suffix, symbols = «prefix» ++ suffix →
    TrackFits B («prefix».foldl rationalTrackStep start)

theorem allPrefixesFit_head
    {B : ℕ} {st : RationalTrackState}
    {s : Bool ⊕ Bool} {rest : List (Bool ⊕ Bool)}
    (hfit : AllPrefixesFit B st (s :: rest)) :
    TrackFits B st := by
  simpa [AllPrefixesFit] using
    hfit [] (s :: rest) (by simp)

theorem allPrefixesFit_tail
    {B : ℕ} {st : RationalTrackState}
    {s : Bool ⊕ Bool} {rest : List (Bool ⊕ Bool)}
    (hfit : AllPrefixesFit B st (s :: rest)) :
    AllPrefixesFit B (rationalTrackStep st s) rest := by
  intro «prefix» suffix heq
  have h := hfit (s :: «prefix») suffix (by
    simp [heq])
  simpa [List.foldl_cons] using h

/-- A complete scan with the leading marker already consumed. The exact
resulting tracks are the fold of the source symbols, and the bounded RAM
cost is linear in the number of symbols. -/
theorem taggedLoop_spec
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool) (start : RationalTrackState)
    (hB : 2 < B)
    (hentryB : (bitWords (framedEntryBits symbols tail)).length < B)
    (hfit : AllPrefixesFit B start symbols) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (pendingEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (pendingEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.vars "entry.marker" = markerWord symbols ∧
        σ.InpBounded B ∧
        RepresentsTrack "hz.num" start.numerator σ ∧
        RepresentsTrack "hz.den" start.denominator σ)
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker)
      (fun σ τ =>
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.vars "entry.marker" = 0 ∧
        RepresentsTrack "hz.num"
          (symbols.foldl rationalTrackStep start).numerator τ ∧
        RepresentsTrack "hz.den"
          (symbols.foldl rationalTrackStep start).denominator τ ∧
        τ.out = σ.out)
      (100 * symbols.length + 5) := by
  induction symbols generalizing start with
  | nil =>
      intro σ ⟨hinp, hremaining, hvalid,
        hmarker, hbounded, hnum, hden⟩
      have hcond :
          (Cond.eq (.var "entry.marker") (.lit 1)).evalB B σ =
            some false := by
        simpa [hmarker, markerWord] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "entry.marker") (by
                rw [hmarker]
                simp [markerWord]
                omega))
            (evalB_lit (by omega : 1 < B)))
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa only [List.length_nil, Nat.mul_zero,
          Nat.zero_add] using
          (Run.while_false (c := readTaggedSymbolAndNextMarker)
            hcond).mono (by
              simp only [Cond.size, Expr.size]
              omega)
      · simpa [pendingEntryBits] using hinp
      · simpa [pendingEntryBits] using hremaining
      · exact hvalid
      · simpa [markerWord] using hmarker
      · simpa using hnum
      · simpa using hden
  | cons s rest ih =>
      intro σ ⟨hinp, hremaining, hvalid,
        hmarker, hbounded, hnum, hden⟩
      have hcurrent := allPrefixesFit_head hfit
      rcases hcurrent with
        ⟨hnumPlace, hdenPlace, hnumSum, hdenSum⟩
      let tag := symbolTag s
      let payload := symbolPayload s
      let remainingBits := framedEntryBits rest tail
      have hpending : pendingEntryBits (s :: rest) tail =
          tag :: payload :: remainingBits := by
        simpa [tag, payload, remainingBits] using
          pending_cons s rest tail
      have hinp' : σ.inp =
          bitWords (tag :: payload :: remainingBits) := by
        simpa [hpending] using hinp
      have hremaining' : σ.vars "input.remaining" =
          (bitWords (tag :: payload :: remainingBits)).length := by
        simpa [hpending] using hremaining
      have hpairB :
          (bitWords (tag :: payload :: remainingBits)).length < B := by
        have hlen := framed_length (s :: rest) tail
        rw [hpending] at hlen
        omega
      have hnextB : (bitWords remainingBits).length < B := by
        simp only [bitWords, List.length_map,
          List.length_cons] at hpairB ⊢
        omega
      have hnumValue :
          start.numerator.value +
            bitWord payload * start.numerator.place < B := by
        cases payload <;> simp [bitWord] <;> omega
      have hdenValue :
          start.denominator.value +
            bitWord payload * start.denominator.place < B := by
        cases payload <;> simp [bitWord] <;> omega
      obtain ⟨υ, hpair, hinpυ, hremainingυ, hvalidυ,
          hnumυ, hdenυ⟩ :=
        readTaggedPayload_spec B tag payload remainingBits
          start.numerator start.denominator hB
          hpairB
          hnumPlace hdenPlace hnumValue hdenValue
          σ ⟨hinp', hremaining', hvalid, hbounded,
            hnum, hden⟩
      have hboundedυ : υ.InpBounded B :=
        hpair.inpBounded hbounded
      obtain ⟨ρ, hmarkerRead, hmarkerρ, hinpρ,
          hremainingρ, hvalidρ⟩ :=
        safeRead_spec B "entry.marker"
          (bitWords remainingBits) 1 (by omega)
          hnextB (by omega) (by decide) (by decide)
          υ ⟨hinpυ, hremainingυ, hvalidυ, hboundedυ⟩
      have hstate : rationalTrackStep start s =
          rationalTrackStep ⟨start.numerator,
            start.denominator⟩ (taggedSymbol tag payload) := by
        cases start
        simp [tag, payload, taggedSymbol_of_symbol]
      have hnumρ : RepresentsTrack "hz.num"
          (rationalTrackStep start s).numerator ρ := by
        have h := representsTrack_frame hmarkerRead
          (by decide) (by decide) (by decide) (by decide)
          hnumυ
        simpa [hstate] using h
      have hdenρ : RepresentsTrack "hz.den"
          (rationalTrackStep start s).denominator ρ := by
        have h := representsTrack_frame hmarkerRead
          (by decide) (by decide) (by decide) (by decide)
          hdenυ
        simpa [hstate] using h
      have hinpρ' : ρ.inp =
          bitWords (pendingEntryBits rest tail) := by
        simpa [remainingBits, framed_tail] using hinpρ
      have hremainingρ' : ρ.vars "input.remaining" =
          (bitWords (pendingEntryBits rest tail)).length := by
        have hlen := framed_length rest tail
        dsimp [remainingBits] at hremainingρ
        omega
      have hmarkerρ' : ρ.vars "entry.marker" =
          markerWord rest := by
        exact hmarkerρ.trans (framed_head rest tail)
      have hRemainingNe : bitWords remainingBits ≠ [] := by
        apply List.ne_nil_of_length_pos
        change 0 < (bitWords (framedEntryBits rest tail)).length
        rw [framed_length]
        omega
      have hvalidρ' : ρ.vars "input.valid" = 1 := by
        simpa only [if_neg hRemainingNe] using hvalidρ
      have hrestB :
          (bitWords (framedEntryBits rest tail)).length < B :=
        hnextB
      obtain ⟨τ, htail, hfinalInp, hfinalRemaining,
        hfinalValid, hfinalMarker, hfinalNum,
        hfinalDen, hfinalOut⟩ :=
        ih (rationalTrackStep start s) hrestB
          (allPrefixesFit_tail hfit)
          ρ ⟨hinpρ', hremainingρ', hvalidρ',
            hmarkerρ', hmarkerRead.inpBounded hboundedυ,
            hnumρ, hdenρ⟩
      have hcond :
          (Cond.eq (.var "entry.marker") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmarker, markerWord] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "entry.marker") (by
                rw [hmarker]
                simp [markerWord]
                omega))
            (evalB_lit (by omega : 1 < B)))
      have hbody : Run B readTaggedSymbolAndNextMarker
          σ ρ 69 := by
        simpa [readTaggedSymbolAndNextMarker] using
          hpair.seq hmarkerRead
      have hrun : Run B
          (.while (.eq (.var "entry.marker") (.lit 1))
            readTaggedSymbolAndNextMarker)
          σ τ (100 * (s :: rest).length + 5) := by
        have h := whileTrueRun hcond hbody htail
        exact h.mono (by
          simp only [List.length_cons, Cond.size, Expr.size]
          omega)
      refine ⟨τ, hrun, hfinalInp, hfinalRemaining,
        hfinalValid, hfinalMarker, ?_, ?_, ?_⟩
      · simpa [List.foldl_cons] using hfinalNum
      · simpa [List.foldl_cons] using hfinalDen
      · rw [hfinalOut, hmarkerRead.out_eq (by decide),
          hpair.out_eq (by decide)]


/-- The ordinary low-endian value always fits below its next binary place. -/
private theorem littleEndianValue_lt_pow (bits : List Bool) :
    littleEndianValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [littleEndianValue]
  | cons b rest ih =>
      cases b <;>
        simp [littleEndianValue, pow_succ] <;>
        omega

private theorem binaryState_value_lt_place (bits : List Bool) :
    (binaryScanState bits).value <
      (binaryScanState bits).place := by
  obtain ⟨hv, hp, _, _⟩ :=
    binaryScanState_invariant bits
  rw [hv, hp]
  exact littleEndianValue_lt_pow bits

theorem filterLeft_length_le
    (symbols : List (Bool ⊕ Bool)) :
    (symbols.filterMap Sum.getLeft?).length ≤ symbols.length := by
  exact List.length_filterMap_le _ _

theorem filterRight_length_le
    (symbols : List (Bool ⊕ Bool)) :
    (symbols.filterMap Sum.getRight?).length ≤ symbols.length := by
  exact List.length_filterMap_le _ _

/-- For each track of a two-track scan, its ordinary value is below the
next place, and the place is at most `2 ^ symbols.length`. -/
theorem rationalTrackState_register_bounds
    (symbols : List (Bool ⊕ Bool)) :
    (rationalTrackState symbols).numerator.value <
      (rationalTrackState symbols).numerator.place ∧
    (rationalTrackState symbols).denominator.value <
      (rationalTrackState symbols).denominator.place ∧
    (rationalTrackState symbols).numerator.place ≤
      2 ^ symbols.length ∧
    (rationalTrackState symbols).denominator.place ≤
      2 ^ symbols.length := by
  have hnvalue :
      (rationalTrackState symbols).numerator.value <
        (rationalTrackState symbols).numerator.place := by
    rw [rationalTrackState_numerator]
    exact binaryState_value_lt_place _
  have hdvalue :
      (rationalTrackState symbols).denominator.value <
        (rationalTrackState symbols).denominator.place := by
    rw [rationalTrackState_denominator]
    exact binaryState_value_lt_place _
  have hnplace :
      (rationalTrackState symbols).numerator.place ≤
        2 ^ symbols.length := by
    rw [rationalTrackState_numerator]
    rw [(binaryScanState_invariant
      (symbols.filterMap Sum.getLeft?)).2.1]
    exact Nat.pow_le_pow_right (by decide)
      (filterLeft_length_le symbols)
  have hdplace :
      (rationalTrackState symbols).denominator.place ≤
        2 ^ symbols.length := by
    rw [rationalTrackState_denominator]
    rw [(binaryScanState_invariant
      (symbols.filterMap Sum.getRight?)).2.1]
    exact Nat.pow_le_pow_right (by decide)
      (filterRight_length_le symbols)
  exact ⟨hnvalue, hdvalue, hnplace, hdplace⟩

/-- One exponential word bound suffices for every prefix of the entry.
This is a register-size bound, not a runtime bound: `B` is encoded with
polynomially many bits because its logarithm is linear in the answer size. -/
theorem emptyTracks_allPrefixesFit
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (hB : 2 ^ (symbols.length + 1) < B) :
    AllPrefixesFit B emptyRationalTrackState symbols := by
  intro «prefix» suffix heq
  have hlen : «prefix».length ≤ symbols.length := by
    rw [heq]
    simp
  have hpow : 2 ^ «prefix».length ≤
      2 ^ symbols.length :=
    Nat.pow_le_pow_right (by decide) hlen
  obtain ⟨hnvalue, hdvalue, hnplace,
    hdplace⟩ := rationalTrackState_register_bounds «prefix»
  have hbound : 2 * (2 ^ symbols.length) < B := by
    simpa [pow_succ, Nat.mul_comm] using hB
  change TrackFits B (rationalTrackState «prefix»)
  unfold TrackFits
  omega

/-- Complete one rational-entry scan from an initialized length-prefixed
input tape. The output tape is unchanged; the two result tracks equal the
public arbitrary-symbol decoder's forward scan. -/
theorem readRationalEntrySymbols_spec
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (tail : List Bool)
    (hB : 2 < B)
    (hentryB : (bitWords (framedEntryBits symbols tail)).length < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (framedEntryBits symbols tail) ∧
        σ.vars "input.remaining" =
          (bitWords (framedEntryBits symbols tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readRationalEntrySymbols
      (fun σ τ =>
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        RepresentsTrack "hz.num"
          (rationalTrackState symbols).numerator τ ∧
        RepresentsTrack "hz.den"
          (rationalTrackState symbols).denominator τ ∧
        τ.out = σ.out)
      (100 * symbols.length + 30) := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hinit, hnumυ, hdenυ,
    hinpυ, houtυ⟩ :=
    initEntryTracks_spec B (by omega) σ trivial
  have hboundedυ : υ.InpBounded B :=
    hinit.inpBounded hbounded
  have hremainingυ : υ.vars "input.remaining" =
      (bitWords (framedEntryBits symbols tail)).length := by
    rw [hinit.frame_var "input.remaining" (by decide)]
    exact hremaining
  have hvalidυ : υ.vars "input.valid" = 1 := by
    rw [hinit.frame_var "input.valid" (by decide)]
    exact hvalid
  obtain ⟨ρ, hmarkerRead, hmarkerρ, hinpρ,
    hremainingρ, hvalidρ⟩ :=
    safeRead_spec B "entry.marker"
      (bitWords (framedEntryBits symbols tail)) 1
      (by omega) hentryB (by omega)
      (by decide) (by decide)
      υ ⟨hinpυ.trans hinp, hremainingυ,
        hvalidυ, hboundedυ⟩
  have hinpρ' : ρ.inp =
      bitWords (pendingEntryBits symbols tail) := by
    simpa [framed_tail] using hinpρ
  have hremainingρ' :
      ρ.vars "input.remaining" =
        (bitWords (pendingEntryBits symbols tail)).length := by
    have hlen := framed_length symbols tail
    omega
  have hmarkerρ' :
      ρ.vars "entry.marker" = markerWord symbols := by
    exact hmarkerρ.trans (framed_head symbols tail)
  have hFramedNe : bitWords (framedEntryBits symbols tail) ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [framed_length]
    omega
  have hvalidρ' : ρ.vars "input.valid" = 1 := by
    simpa only [if_neg hFramedNe] using hvalidρ
  have hnumρ : RepresentsTrack "hz.num"
      emptyRationalTrackState.numerator ρ := by
    apply representsTrack_frame hmarkerRead
      (by decide) (by decide) (by decide) (by decide)
    simpa [emptyRationalTrackState] using hnumυ
  have hdenρ : RepresentsTrack "hz.den"
      emptyRationalTrackState.denominator ρ := by
    apply representsTrack_frame hmarkerRead
      (by decide) (by decide) (by decide) (by decide)
    simpa [emptyRationalTrackState] using hdenυ
  obtain ⟨τ, hloop, hfinalInp, hfinalRemaining,
    hfinalValid, _, hfinalNum, hfinalDen,
    hfinalOut⟩ :=
    taggedLoop_spec B symbols tail
      emptyRationalTrackState hB hentryB
      (emptyTracks_allPrefixesFit B symbols htracksB)
      ρ ⟨hinpρ', hremainingρ', hvalidρ',
        hmarkerρ', hmarkerRead.inpBounded hboundedυ,
        hnumρ, hdenρ⟩
  have hrun : Run B readRationalEntrySymbols
      σ τ (100 * symbols.length + 30) := by
    simpa only [readRationalEntrySymbols] using
      (hinit.seq (hmarkerRead.seq hloop)).mono
        (K' := 100 * symbols.length + 30) (by omega)
  refine ⟨τ, hrun, hfinalInp, hfinalRemaining,
    hfinalValid, ?_, ?_, ?_⟩
  · simpa [rationalTrackState] using hfinalNum
  · simpa [rationalTrackState] using hfinalDen
  · rw [hfinalOut, hmarkerRead.out_eq (by decide),
      houtυ]

end HZTaggedEntryLoopRAM
end FairDivision.FE.Hardness
