import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBinaryTrackUpdateRAM
import Lax109476Proofs.RamInput
import Lax808846Proofs.Frame

/-!
# IMP+ input program for one arbitrary HZ rational entry

The public FE entry format is a sequence of three-bit tagged symbols
`[true, tag, bit]`, followed by the one-bit terminator `[false]`.
`RamInput.safeRead` tracks exhaustion and sets `input.valid` to zero on a
short word. The program below first reads the marker; while it is true,
it reads tag and payload, updates exactly one binary track, and reads the
next marker. After the loop, a caller must check `input.valid = 1` before
using the two track values. This matches the source parser's rejection of
truncated triples.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZTaggedSymbolInputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open HZBinaryTrackUpdateRAM
open LiteralBitEmitterRAM

/-- Reset both forward binary-decoder tracks to their empty-stream state. -/
def initEntryTracks : Com :=
  .seq (.assign "hz.num.value" (.lit 0))
    (.seq (.assign "hz.num.place" (.lit 1))
      (.seq (.assign "hz.num.lastZero" (.lit 0))
        (.seq (.assign "hz.num.seen" (.lit 0))
          (.seq (.assign "hz.den.value" (.lit 0))
            (.seq (.assign "hz.den.place" (.lit 1))
              (.seq (.assign "hz.den.lastZero" (.lit 0))
                (.assign "hz.den.seen" (.lit 0))))))))

/-- Eight constant assignments establish the exact empty-track
invariant without consuming input or writing output. -/
theorem initEntryTracks_spec (B : ℕ) (hB : 1 < B) :
    Spec B (fun _ => True) initEntryTracks
      (fun σ τ =>
        RepresentsTrack "hz.num" (binaryScanState []) τ ∧
        RepresentsTrack "hz.den" (binaryScanState []) τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      16 := by
  intro σ _
  run_vcg
  all_goals simp [initEntryTracks, RepresentsTrack,
    binaryScanState, LiteralBitEmitterRAM.bitWord,
    Env.setVar]

/-- Read one tag/payload pair and update the selected track. A malformed
short triple flips `input.valid` to zero; the caller rejects that state. -/
def readTaggedPayload : Com :=
  .seq (safeRead "entry.tag")
    (.seq (safeRead "entry.bit")
      (.ite (.eq (.var "entry.tag") (.lit 0))
        (updateTrack "hz.num")
        (updateTrack "hz.den")))

/-- A command that leaves a named track's four registers untouched
preserves that track's exact semantic state. -/
theorem representsTrack_frame {B N : ℕ} {c : Com}
    {σ τ : Env} {name : String} {st : BinaryScanState}
    (hr : Run B c σ τ N)
    (hv : name ++ ".value" ∉ c.wvars)
    (hp : name ++ ".place" ∉ c.wvars)
    (hl : name ++ ".lastZero" ∉ c.wvars)
    (hs : name ++ ".seen" ∉ c.wvars)
    (h : RepresentsTrack name st σ) :
    RepresentsTrack name st τ := by
  unfold RepresentsTrack at h ⊢
  simpa only [hr.frame_var (name ++ ".value") hv,
    hr.frame_var (name ++ ".place") hp,
    hr.frame_var (name ++ ".lastZero") hl,
    hr.frame_var (name ++ ".seen") hs] using h

/-- Interpret the pair of source bits as one four-symbol-alphabet element. -/
def taggedSymbol (tag payload : Bool) : Bool ⊕ Bool :=
  if tag then .inr payload else .inl payload

/-- Two safe reads consume one complete tag/payload pair. The exact
forward binary state is updated in the selected track, while the input
remaining/valid fields and the other track are retained. -/
theorem readTaggedPayload_spec
    (B : ℕ) (tag payload : Bool) (tail : List Bool)
    (num den : BinaryScanState)
    (hB : 2 < B)
    (hlength : (bitWords (tag :: payload :: tail)).length < B)
    (hnumPlace : 2 * num.place < B)
    (hdenPlace : 2 * den.place < B)
    (hnumValue : num.value + bitWord payload * num.place < B)
    (hdenValue : den.value + bitWord payload * den.place < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (tag :: payload :: tail) ∧
        σ.vars "input.remaining" =
          (bitWords (tag :: payload :: tail)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧
        RepresentsTrack "hz.num" num σ ∧
        RepresentsTrack "hz.den" den σ)
      readTaggedPayload
      (fun _ τ =>
        τ.inp = bitWords tail ∧
        τ.vars "input.remaining" = (bitWords tail).length ∧
        τ.vars "input.valid" = 1 ∧
        RepresentsTrack "hz.num"
          (rationalTrackStep ⟨num, den⟩
            (taggedSymbol tag payload)).numerator τ ∧
        RepresentsTrack "hz.den"
          (rationalTrackStep ⟨num, den⟩
            (taggedSymbol tag payload)).denominator τ)
      60 := by
  intro σ ⟨hinp, hremaining, hvalid, hbounded,
    hnum, hden⟩
  have htailB : (bitWords (payload :: tail)).length < B := by
    simp only [bitWords, List.length_map,
      List.length_cons] at hlength ⊢
    omega
  obtain ⟨υ, htagRun, htagValue, hinpυ,
      hremainingυ, hvalidυ⟩ :=
    safeRead_spec B "entry.tag"
      (bitWords (tag :: payload :: tail)) 1
      (by omega) hlength (by omega)
      (by decide) (by decide)
      σ ⟨hinp, hremaining, hvalid, hbounded⟩
  have htag : υ.vars "entry.tag" = bitWord tag := by
    simpa [bitWords] using htagValue
  have hnumυ : RepresentsTrack "hz.num" num υ :=
    representsTrack_frame htagRun
      (by decide) (by decide) (by decide) (by decide) hnum
  have hdenυ : RepresentsTrack "hz.den" den υ :=
    representsTrack_frame htagRun
      (by decide) (by decide) (by decide) (by decide) hden
  have hboundedυ : υ.InpBounded B :=
    htagRun.inpBounded hbounded
  have hvalidυ' : υ.vars "input.valid" = 1 := by
    simpa [bitWords] using hvalidυ
  have hremainingυ' : υ.vars "input.remaining" =
      (bitWords (payload :: tail)).length := by
    simpa [bitWords] using hremainingυ
  obtain ⟨θ, hbitRun, hbitValue, hinpθ,
      hremainingθ, hvalidθ⟩ :=
    safeRead_spec B "entry.bit"
      (bitWords (payload :: tail)) 1
      (by omega) htailB (by omega)
      (by decide) (by decide)
      υ ⟨hinpυ, hremainingυ', hvalidυ', hboundedυ⟩
  have hbit : θ.vars "entry.bit" = bitWord payload := by
    simpa [bitWords] using hbitValue
  have hinput : θ.inp = bitWords tail := by
    simpa [bitWords] using hinpθ
  have hremaining' : θ.vars "input.remaining" =
      (bitWords tail).length := by
    simpa [bitWords] using hremainingθ
  have hvalid' : θ.vars "input.valid" = 1 := by
    simpa [bitWords] using hvalidθ
  have htagθ : θ.vars "entry.tag" = bitWord tag := by
    rw [hbitRun.frame_var "entry.tag" (by decide)]
    exact htag
  have hnumθ : RepresentsTrack "hz.num" num θ :=
    representsTrack_frame hbitRun
      (by decide) (by decide) (by decide) (by decide) hnumυ
  have hdenθ : RepresentsTrack "hz.den" den θ :=
    representsTrack_frame hbitRun
      (by decide) (by decide) (by decide) (by decide) hdenυ
  have hcond :
      (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
        some (bitWord tag == 0) := by
    simpa [htagθ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := θ)
          (x := "entry.tag") (by
            rw [htagθ]
            cases tag <;> simp [bitWord] <;> omega))
        (evalB_lit (by omega : 0 < B)))
  cases tag with
  | false =>
      have htrue :
          (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
            some true := by simpa [bitWord] using hcond
      obtain ⟨τ, hupdate, hnewNum, _⟩ :=
        updateTrack_spec B "hz.num" num payload
          hB hnumPlace hnumValue
          (by decide) θ ⟨hnumθ, hbit⟩
      have hdenτ : RepresentsTrack "hz.den" den τ :=
        representsTrack_frame hupdate
          (by decide) (by decide) (by decide) (by decide) hdenθ
      have hbranch : Run B readTaggedPayload σ τ 60 := by
        have hr := Run.ite_true
          (d := updateTrack "hz.den") htrue hupdate
        simpa [readTaggedPayload] using
          (htagRun.seq (hbitRun.seq hr)).mono (by
            simp only [Cond.size, Expr.size]
            omega)
      refine ⟨τ, hbranch, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hupdate.frame_inp (by decide)]
        exact hinput
      · rw [hupdate.frame_var "input.remaining" (by decide)]
        exact hremaining'
      · rw [hupdate.frame_var "input.valid" (by decide)]
        exact hvalid'
      · simpa [taggedSymbol, rationalTrackStep] using hnewNum
      · simpa [taggedSymbol, rationalTrackStep] using hdenτ
  | true =>
      have hfalse :
          (Cond.eq (.var "entry.tag") (.lit 0)).evalB B θ =
            some false := by simpa [bitWord] using hcond
      obtain ⟨τ, hupdate, hnewDen, _⟩ :=
        updateTrack_spec B "hz.den" den payload
          hB hdenPlace hdenValue
          (by decide) θ ⟨hdenθ, hbit⟩
      have hnumτ : RepresentsTrack "hz.num" num τ :=
        representsTrack_frame hupdate
          (by decide) (by decide) (by decide) (by decide) hnumθ
      have hbranch : Run B readTaggedPayload σ τ 60 := by
        have hr := Run.ite_false
          (c := updateTrack "hz.num") hfalse hupdate
        simpa [readTaggedPayload] using
          (htagRun.seq (hbitRun.seq hr)).mono (by
            simp only [Cond.size, Expr.size]
            omega)
      refine ⟨τ, hbranch, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hupdate.frame_inp (by decide)]
        exact hinput
      · rw [hupdate.frame_var "input.remaining" (by decide)]
        exact hremaining'
      · rw [hupdate.frame_var "input.valid" (by decide)]
        exact hvalid'
      · simpa [taggedSymbol, rationalTrackStep] using hnumτ
      · simpa [taggedSymbol, rationalTrackStep] using hnewDen

/-- Compose one true-condition loop body with a terminating run of
the same bounded IMP+ while command. -/
theorem whileTrueRun {B K L : ℕ}
    {condition : Cond} {body : Com}
    {σ υ τ : Env}
    (hcondition : condition.evalB B σ = some true)
    (hbody : Run B body σ υ K)
    (htail : Run B (.while condition body) υ τ L) :
    Run B (.while condition body) σ τ
      (1 + condition.size + K + L) := by
  obtain ⟨k, hk, hbodyStep⟩ := hbody
  obtain ⟨l, hl, htailStep⟩ := htail
  exact ⟨1 + condition.size + k + l,
    by omega,
    .while_true hcondition hbodyStep htailStep⟩

/-- Consume one complete symbol block and fetch the next marker. -/
def readTaggedSymbolAndNextMarker : Com :=
  .seq readTaggedPayload (safeRead "entry.marker")

/-- Consume the complete three-bit-symbol stream and its false end marker.
The bounded input length decreases on each successful loop iteration; an
exhausted input makes `safeRead` set the marker to zero and `input.valid` to
zero. -/
def readRationalEntrySymbols : Com :=
  .seq initEntryTracks
    (.seq (safeRead "entry.marker")
      (.while (.eq (.var "entry.marker") (.lit 1))
        readTaggedSymbolAndNextMarker))

end HZTaggedSymbolInputRAM
end FairDivision.FE.Hardness
