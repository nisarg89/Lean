import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZTruncatedPairRAM

/-!
# Total RAM scan of a malformed HZ rational entry

The failed source parser has a complete-symbol prefix and one of three
short endings. The machine follows those complete symbols exactly, then
its safe-read flag records the missing marker or missing tagged payload.
This establishes termination and an explicit linear instruction allowance
for one malformed entry.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZMalformedEntryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZBinaryTrackUpdateRAM HZTaggedEntryLoopRAM HZMalformedEntryShape
open HZTruncatedPairRAM

/-- Complete triples already consumed conceptually, followed by the
truncated suffix. -/
def malformedEntryBits (symbols : List (Bool ⊕ Bool))
    (suffix : List Bool) : List Bool :=
  symbols.flatMap FairDivision.FE.rationalSymbolBits ++ suffix

/-- The loop entry condition after the current marker has been safely read.
It accommodates the missing-marker case, which has already set validity
to zero, and the two true-marker short-pair cases. -/
def MalformedLoopInput (B : ℕ)
    (symbols : List (Bool ⊕ Bool)) (suffix : List Bool)
    (st : RationalTrackState) (σ : Env) : Prop :=
  let words := bitWords (malformedEntryBits symbols suffix)
  σ.inp = words.tail ∧
  σ.vars "input.remaining" = words.length - 1 ∧
  σ.vars "input.valid" =
    (if words = [] then 0 else 1) ∧
  σ.vars "entry.marker" = words.headD 0 ∧
  σ.InpBounded B ∧
  RepresentsTrack "hz.num" st.numerator σ ∧
  RepresentsTrack "hz.den" st.denominator σ

/-- The tagged-symbol while loop exits invalid after all complete triples
and a truncated suffix. Its allowance is linear in the prefix length. -/
theorem malformedLoop_spec
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (suffix : List Bool) (start : RationalTrackState)
    (hB : 2 < B)
    (hshort : IsTruncatedSuffix suffix)
    (hwordB : (bitWords
      (malformedEntryBits symbols suffix)).length < B)
    (hfit : AllPrefixesFit B start symbols) :
    Spec B
      (MalformedLoopInput B symbols suffix start)
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker)
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.vars "entry.marker" = 0 ∧
        τ.out = σ.out)
      (100 * symbols.length + 100) := by
  induction symbols generalizing start with
  | nil =>
      intro σ hpre
      rcases hshort with rfl | rfl | ⟨tag, rfl⟩
      · rcases hpre with
          ⟨hinp, hremaining, hvalid,
            hmarker, _, _, _⟩
        have hm : σ.vars "entry.marker" = 0 := by
          simpa [MalformedLoopInput, malformedEntryBits,
            bitWords] using hmarker
        have hcond :
            (Cond.eq (.var "entry.marker") (.lit 1)).evalB B σ =
              some false := by
          simpa [hm] using
            (evalB_condEq
              (evalB_var (B := B) (σ := σ)
                (x := "entry.marker") (by omega))
              (evalB_lit (B := B) (σ := σ)
                (by omega : 1 < B)))
        have hrun : Run B
            (.while (.eq (.var "entry.marker") (.lit 1))
              readTaggedSymbolAndNextMarker)
            σ σ 100 :=
          (Run.while_false
            (c := readTaggedSymbolAndNextMarker) hcond).mono
            (by simp only [Cond.size, Expr.size]; omega)
        refine ⟨σ, by simpa using hrun, ?_, ?_, ?_, ?_, rfl⟩
        · simpa [MalformedLoopInput, malformedEntryBits,
            bitWords] using hinp
        · simpa [MalformedLoopInput, malformedEntryBits,
            bitWords] using hremaining
        · simpa [MalformedLoopInput, malformedEntryBits,
            bitWords] using hvalid
        · simpa [MalformedLoopInput, malformedEntryBits,
            bitWords] using hmarker
      · rcases hpre with
          ⟨hinp, hremaining, hvalid,
            hmarker, hbounded, hnum, hden⟩
        obtain ⟨τ, hrun, hi, hr, hv, hm, ho⟩ :=
          truncatedPairLoop_spec B [] false
            start.numerator start.denominator
            hB (Or.inl ⟨rfl, rfl⟩)
            (by
              have h := hfit [] [] (by simp)
              simpa using h)
            σ ⟨by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hinp,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hremaining,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hvalid,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords, bitWord] using hmarker,
              hbounded, hnum, hden⟩
        exact ⟨τ, by simpa using hrun,
          hi, hr, hv, hm, ho⟩
      · rcases hpre with
          ⟨hinp, hremaining, hvalid,
            hmarker, hbounded, hnum, hden⟩
        obtain ⟨τ, hrun, hi, hr, hv, hm, ho⟩ :=
          truncatedPairLoop_spec B [tag] tag
            start.numerator start.denominator
            hB (Or.inr rfl)
            (by
              have h := hfit [] [] (by simp)
              simpa using h)
            σ ⟨by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hinp,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hremaining,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords] using hvalid,
              by simpa [MalformedLoopInput,
                malformedEntryBits, bitWords, bitWord] using hmarker,
              hbounded, hnum, hden⟩
        exact ⟨τ, by simpa using hrun,
          hi, hr, hv, hm, ho⟩
  | cons s rest ih =>
      intro σ hpre
      rcases hpre with
        ⟨hinp, hremaining, hvalid,
          hmarker, hbounded, hnum, hden⟩
      let tag := symbolTag s
      let payload := symbolPayload s
      let remainingBits := malformedEntryBits rest suffix
      have hsource : malformedEntryBits (s :: rest) suffix =
          true :: tag :: payload :: remainingBits := by
        cases s <;>
          rfl
      have hinp' : σ.inp =
          bitWords (tag :: payload :: remainingBits) := by
        simpa [MalformedLoopInput, hsource, bitWords]
          using hinp
      have hremaining' : σ.vars "input.remaining" =
          (bitWords (tag :: payload :: remainingBits)).length := by
        simpa [MalformedLoopInput, hsource, bitWords]
          using hremaining
      have hvalid' : σ.vars "input.valid" = 1 := by
        simpa [MalformedLoopInput, hsource,
          bitWords] using hvalid
      have hmarker' : σ.vars "entry.marker" = 1 := by
        simpa [MalformedLoopInput, hsource,
          bitWords, bitWord] using hmarker
      have hpairB :
          (bitWords (tag :: payload :: remainingBits)).length < B := by
        have hfull := hwordB
        rw [hsource] at hfull
        simp only [bitWords, List.length_map,
          List.length_cons] at hfull ⊢
        omega
      have hnextB : (bitWords remainingBits).length < B := by
        simp only [bitWords, List.length_map,
          List.length_cons] at hpairB ⊢
        omega
      have hcurrent := allPrefixesFit_head hfit
      rcases hcurrent with
        ⟨hnumPlace, hdenPlace, hnumSum, hdenSum⟩
      have hnumValue : start.numerator.value +
          bitWord payload * start.numerator.place < B := by
        cases payload <;> simp [bitWord] <;> omega
      have hdenValue : start.denominator.value +
          bitWord payload * start.denominator.place < B := by
        cases payload <;> simp [bitWord] <;> omega
      obtain ⟨υ, hpair, hinpυ, hremainingυ,
        hvalidυ, hnumυ, hdenυ⟩ :=
        readTaggedPayload_spec B tag payload remainingBits
          start.numerator start.denominator hB
          hpairB hnumPlace hdenPlace hnumValue hdenValue
          σ ⟨hinp', hremaining', hvalid',
            hbounded, hnum, hden⟩
      obtain ⟨ρ, hread, hreadMarker, hinpρ,
        hremainingρ, hvalidρ⟩ :=
        safeRead_spec B "entry.marker"
          (bitWords remainingBits) 1
          (by omega) hnextB (by omega)
          (by decide) (by decide)
          υ ⟨hinpυ, hremainingυ, hvalidυ,
            hpair.inpBounded hbounded⟩
      have hstate : rationalTrackStep start s =
          rationalTrackStep ⟨start.numerator,
            start.denominator⟩ (taggedSymbol tag payload) := by
        cases start
        cases s <;> rfl
      have hnumρ : RepresentsTrack "hz.num"
          (rationalTrackStep start s).numerator ρ := by
        have h := representsTrack_frame (name := "hz.num") hread
          (by decide) (by decide) (by decide) (by decide)
          hnumυ
        simpa [hstate] using h
      have hdenρ : RepresentsTrack "hz.den"
          (rationalTrackStep start s).denominator ρ := by
        have h := representsTrack_frame (name := "hz.den") hread
          (by decide) (by decide) (by decide) (by decide)
          hdenυ
        simpa [hstate] using h
      have hnextPre : MalformedLoopInput B rest suffix
          (rationalTrackStep start s) ρ := by
        exact ⟨by simpa [remainingBits] using hinpρ,
          by simpa [remainingBits] using hremainingρ,
          by simpa [remainingBits, bitWords]
            using hvalidρ,
          by simpa [remainingBits] using hreadMarker,
          hread.inpBounded (hpair.inpBounded hbounded),
          hnumρ, hdenρ⟩
      obtain ⟨τ, htail, hfinalInp, hfinalRemaining,
        hfinalValid, hfinalMarker, hfinalOut⟩ :=
        ih (rationalTrackStep start s) hnextB
          (allPrefixesFit_tail hfit) ρ hnextPre
      have hcondition :
          (Cond.eq (.var "entry.marker") (.lit 1)).evalB B σ =
            some true := by
        simpa [hmarker'] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "entry.marker") (by
                rw [hmarker']
                omega))
            (evalB_lit (B := B) (σ := σ)
              (by omega : 1 < B)))
      have hbody : Run B readTaggedSymbolAndNextMarker
          σ ρ 69 := by
        simpa [readTaggedSymbolAndNextMarker] using
          hpair.seq hread
      have hrun : Run B
          (.while (.eq (.var "entry.marker") (.lit 1))
            readTaggedSymbolAndNextMarker)
          σ τ (100 * (s :: rest).length + 100) := by
        exact (whileTrueRun hcondition hbody htail).mono
          (by simp only [List.length_cons, Cond.size,
            Expr.size]; omega)
      refine ⟨τ, hrun, hfinalInp, hfinalRemaining,
        hfinalValid, hfinalMarker, ?_⟩
      rw [hfinalOut, hread.out_eq (by decide),
        hpair.out_eq (by decide)]

/-- The full entry command rejects a truncated stream and terminates at
linear cost in the number of complete symbols already present. -/
theorem readMalformedRationalEntry_spec
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (suffix : List Bool)
    (hB : 2 < B)
    (hshort : IsTruncatedSuffix suffix)
    (hwordB : (bitWords
      (malformedEntryBits symbols suffix)).length < B)
    (htracksB : 2 ^ (symbols.length + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (malformedEntryBits symbols suffix) ∧
        σ.vars "input.remaining" =
          (bitWords
            (malformedEntryBits symbols suffix)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readRationalEntrySymbols
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.out = σ.out)
      (100 * symbols.length + 125) := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hinit, hnumυ, hdenυ,
    hinpυ, houtυ⟩ :=
    initEntryTracks_spec B (by omega) σ trivial
  obtain ⟨ρ, hread, hmarkerρ, hinpρ,
    hremainingρ, hvalidρ⟩ :=
    safeRead_spec B "entry.marker"
      (bitWords (malformedEntryBits symbols suffix)) 1
      (by omega) hwordB (by omega)
      (by decide) (by decide)
      υ ⟨hinpυ.trans hinp,
        by rw [hinit.frame_var "input.remaining"
            (by decide)]; exact hremaining,
        by rw [hinit.frame_var "input.valid"
            (by decide)]; exact hvalid,
        hinit.inpBounded hbounded⟩
  have hpre : MalformedLoopInput B symbols suffix
      emptyRationalTrackState ρ := by
    refine ⟨hinpρ, hremainingρ, ?_, hmarkerρ,
      hread.inpBounded (hinit.inpBounded hbounded),
      ?_, ?_⟩
    · simpa [bitWords] using hvalidρ
    · exact representsTrack_frame (name := "hz.num") hread
        (by decide) (by decide) (by decide) (by decide)
        (by simpa [emptyRationalTrackState] using hnumυ)
    · exact representsTrack_frame (name := "hz.den") hread
        (by decide) (by decide) (by decide) (by decide)
        (by simpa [emptyRationalTrackState] using hdenυ)
  obtain ⟨τ, hloop, hinpτ, hremainingτ,
    hvalidτ, _, houtτ⟩ :=
    malformedLoop_spec B symbols suffix
      emptyRationalTrackState hB hshort hwordB
      (emptyTracks_allPrefixesFit B symbols htracksB)
      ρ hpre
  refine ⟨τ, ?_, hinpτ, hremainingτ,
    hvalidτ, ?_⟩
  · simpa only [readRationalEntrySymbols] using
      (hinit.seq (hread.seq hloop)).mono
        (K' := 100 * symbols.length + 125) (by omega)
  · rw [houtτ, hread.out_eq (by decide), houtυ]


/-- A complete tagged-symbol prefix contains at least one input bit for
each symbol. The true length is three times the symbol count. -/
private theorem symbolCount_le_bits
    (symbols : List (Bool ⊕ Bool)) :
    symbols.length ≤
      (symbols.flatMap FairDivision.FE.rationalSymbolBits).length := by
  induction symbols with
  | nil => simp
  | cons first rest ih =>
      have hlen : (FairDivision.FE.rationalSymbolBits first).length = 3 := by
        cases first <;> rfl
      simp only [List.flatMap_cons, List.length_append,
        List.length_cons, hlen]
      omega

/-- Every rejected source entry has a terminating RAM run. This version
uses a uniform allowance linear in the actual malformed input length. -/
theorem rejectedEntryRAM_spec
    (B : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hreject :
      FairDivision.FE.parseRationalEntryPrefix bits = none) :
    Spec B
      (fun σ =>
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readRationalEntrySymbols
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.out = σ.out)
      (100 * bits.length + 125) := by
  obtain ⟨symbols, suffix, hshape, hshort⟩ :=
    parse_none_truncated_shape bits hreject
  have hsymbols : symbols.length ≤ bits.length := by
    rw [hshape]
    have h := symbolCount_le_bits symbols
    simp only [List.length_append]
    omega
  have hwordLen : (bitWords bits).length < B := by
    have hlen := Nat.lt_two_pow_self (n := bits.length)
    have hpow := Nat.pow_le_pow_right
      (by decide : 0 < 2)
      (Nat.le_succ bits.length)
    simp [bitWords]
    exact hlen.trans (hpow.trans_lt hB)
  have htracks : 2 ^ (symbols.length + 1) < B := by
    exact (Nat.pow_le_pow_right (by decide)
      (by omega)).trans_lt hB
  have htwo : 2 ≤ 2 ^ (bits.length + 1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ bits.length + 1 by omega))
  intro σ hpre
  obtain ⟨τ, hrun, hinpτ, hremainingτ,
    hvalidτ, houtτ⟩ :=
    readMalformedRationalEntry_spec
      B symbols suffix (htwo.trans_lt hB) hshort
      (by simpa [hshape, malformedEntryBits] using hwordLen)
      htracks σ
      (by simpa [hshape, malformedEntryBits] using hpre)
  refine ⟨τ, hrun.mono (by omega),
    hinpτ, hremainingτ, hvalidτ, houtτ⟩

end HZMalformedEntryRAM
end FairDivision.FE.Hardness
