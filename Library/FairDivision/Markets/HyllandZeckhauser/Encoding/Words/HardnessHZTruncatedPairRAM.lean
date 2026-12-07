import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZShortTaggedPairRAM

/-!
# The two short-symbol leaves of the malformed HZ entry scanner

The public parser rejects a true marker followed by zero or one bits.
The RAM reader nevertheless terminates: both safe reads return, one binary
track is updated with the default zero payload, the next marker read sees
an empty tape and makes the loop exit. The validity flag remains zero.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZTruncatedPairRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM HZTaggedSymbolInputRAM
open HZBinaryTrackUpdateRAM HZTaggedEntryLoopRAM
open HZShortTaggedPairRAM

/-- The pair reader terminates even when its tag or payload is absent.
The absent payload is zero and the validity flag records the failure. -/
theorem readTaggedPayload_short_spec
    (B : ℕ) (tagBits : List Bool) (tag : Bool)
    (num den : BinaryScanState)
    (hB : 2 < B)
    (hshort : ShortTagBits tagBits tag)
    (hfit : TrackFits B ⟨num, den⟩) :
    Spec B
      (fun σ =>
        σ.inp = bitWords tagBits ∧
        σ.vars "input.remaining" = tagBits.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧
        RepresentsTrack "hz.num" num σ ∧
        RepresentsTrack "hz.den" den σ)
      readTaggedPayload
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.out = σ.out)
      60 := by
  intro σ ⟨hinp, hremaining, hvalid,
    hbounded, hnum, hden⟩
  obtain ⟨θ, hpair, hinpθ, hremainingθ,
    hvalidθ, htagθ, hbitθ, houtθ⟩ :=
    readShortTagAndBit_spec B tagBits tag hB hshort
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  have hnumθ : RepresentsTrack "hz.num" num θ :=
    representsTrack_frame hpair
      (by decide) (by decide) (by decide) (by decide)
      hnum
  have hdenθ : RepresentsTrack "hz.den" den θ :=
    representsTrack_frame hpair
      (by decide) (by decide) (by decide) (by decide)
      hden
  have hcond :
      (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
        some (bitWord tag == 0) := by
    simpa [htagθ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := θ)
          (x := "entry.tag") (by
            rw [htagθ]
            cases tag <;> simp [bitWord] <;> omega))
        (evalB_lit (B := B) (σ := θ) (by omega : 0 < B)))
  have hNumBound : num.value < B :=
    (Nat.le_add_right num.value num.place).trans_lt hfit.2.2.1
  have hDenBound : den.value < B :=
    (Nat.le_add_right den.value den.place).trans_lt hfit.2.2.2
  cases tag with
  | false =>
      have hnumValue : num.value +
          bitWord false * num.place < B := by
        simpa [bitWord] using
          hNumBound
      obtain ⟨τ, hupdate, _, _⟩ :=
        updateTrack_spec B "hz.num" num false hB
          hfit.1 hnumValue (by decide)
          θ ⟨hnumθ, by simpa [bitWord] using hbitθ⟩
      have htrue :
          (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
            some true := by simpa [bitWord] using hcond
      have hbranch := Run.ite_true
        (d := updateTrack "hz.den") htrue hupdate
      have hrun : Run B readTaggedPayload σ τ 60 := by
        rcases hpair with ⟨k, hk, hpairStep⟩
        cases hpairStep with
        | seq htagStep hbitStep =>
            simpa [readTaggedPayload] using
              ((Run.of_bigStepB htagStep).seq
                ((Run.of_bigStepB hbitStep).seq hbranch)).mono
                (K' := 60) (by
                  simp only [Cond.size, Expr.size]; omega)
      refine ⟨τ, hrun, ?_, ?_, ?_, ?_⟩
      · rw [hupdate.frame_inp (by decide)]
        exact hinpθ
      · rw [hupdate.frame_var "input.remaining" (by decide)]
        exact hremainingθ
      · rw [hupdate.frame_var "input.valid" (by decide)]
        exact hvalidθ
      · rw [hupdate.out_eq (by decide), houtθ]
  | true =>
      have hdenValue : den.value +
          bitWord false * den.place < B := by
        simpa [bitWord] using
          hDenBound
      obtain ⟨τ, hupdate, _, _⟩ :=
        updateTrack_spec B "hz.den" den false hB
          hfit.2.1 hdenValue (by decide)
          θ ⟨hdenθ, by simpa [bitWord] using hbitθ⟩
      have hfalse :
          (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
            some false := by simpa [bitWord] using hcond
      have hbranch := Run.ite_false
        (c := updateTrack "hz.num") hfalse hupdate
      have hrun : Run B readTaggedPayload σ τ 60 := by
        rcases hpair with ⟨k, hk, hpairStep⟩
        cases hpairStep with
        | seq htagStep hbitStep =>
            simpa [readTaggedPayload] using
              ((Run.of_bigStepB htagStep).seq
                ((Run.of_bigStepB hbitStep).seq hbranch)).mono
                (K' := 60) (by
                  simp only [Cond.size, Expr.size]; omega)
      refine ⟨τ, hrun, ?_, ?_, ?_, ?_⟩
      · rw [hupdate.frame_inp (by decide)]
        exact hinpθ
      · rw [hupdate.frame_var "input.remaining" (by decide)]
        exact hremainingθ
      · rw [hupdate.frame_var "input.valid" (by decide)]
        exact hvalidθ
      · rw [hupdate.out_eq (by decide), houtθ]

/-- With the true marker already in the register, a short tag/payload
suffix runs one body iteration, records invalidity and exits. -/
theorem truncatedPairLoop_spec
    (B : ℕ) (tagBits : List Bool) (tag : Bool)
    (num den : BinaryScanState)
    (hB : 2 < B)
    (hshort : ShortTagBits tagBits tag)
    (hfit : TrackFits B ⟨num, den⟩) :
    Spec B
      (fun σ =>
        σ.inp = bitWords tagBits ∧
        σ.vars "input.remaining" = tagBits.length ∧
        σ.vars "input.valid" = 1 ∧
        σ.vars "entry.marker" = 1 ∧
        σ.InpBounded B ∧
        RepresentsTrack "hz.num" num σ ∧
        RepresentsTrack "hz.den" den σ)
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker)
      (fun σ τ =>
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.valid" = 0 ∧
        τ.vars "entry.marker" = 0 ∧
        τ.out = σ.out)
      100 := by
  intro σ ⟨hinp, hremaining, hvalid,
    hmarker, hbounded, hnum, hden⟩
  obtain ⟨υ, hpair, hinpυ, hremainingυ,
    hvalidυ, houtυ⟩ :=
    readTaggedPayload_short_spec B tagBits tag
      num den hB hshort hfit
      σ ⟨hinp, hremaining, hvalid,
        hbounded, hnum, hden⟩
  obtain ⟨ρ, hmarkerRead, hmarkerρ, hinpρ,
    hremainingρ, hvalidρ⟩ :=
    safeRead_spec B "entry.marker" [] 0
      (by omega) (by simp; omega) (by omega)
      (by decide) (by decide)
      υ ⟨hinpυ, hremainingυ, hvalidυ,
        hpair.inpBounded hbounded⟩
  simp at hmarkerρ hinpρ hremainingρ hvalidρ
  have hbody : Run B readTaggedSymbolAndNextMarker
      σ ρ 69 := by
    simpa [readTaggedSymbolAndNextMarker] using
      hpair.seq hmarkerRead
  have hfalse :
      (Cond.eq (.var "entry.marker") (.lit 1)).evalB B ρ =
        some false := by
    simpa [hmarkerρ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := ρ)
          (x := "entry.marker") (by
            rw [hmarkerρ]
            omega))
        (evalB_lit (B := B) (σ := ρ) (by omega : 1 < B)))
  have htail : Run B
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker) ρ ρ 5 := by
    exact (Run.while_false
      (c := readTaggedSymbolAndNextMarker) hfalse).mono (by
        simp [Cond.size, Expr.size])
  have htrue :
      (Cond.eq (.var "entry.marker") (.lit 1)).evalB B σ =
        some true := by
    simpa [hmarker] using
      (evalB_condEq
        (evalB_var (B := B) (σ := σ)
          (x := "entry.marker") (by
            rw [hmarker]
            omega))
        (evalB_lit (B := B) (σ := σ) (by omega : 1 < B)))
  have hrun : Run B
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker) σ ρ 100 := by
    exact (whileTrueRun htrue hbody htail).mono
      (by simp only [Cond.size, Expr.size]; omega)
  refine ⟨ρ, hrun, hinpρ, hremainingρ,
    hvalidρ, hmarkerρ, ?_⟩
  rw [hmarkerRead.out_eq (by decide), houtυ]

end HZTruncatedPairRAM
end FairDivision.FE.Hardness
