import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZTaggedEntryLoopRAM

/-!
# Finish the two binary tracks of a parsed HZ rational entry

Mathlib's decoder treats a nonempty track ending in zero by adding the next
binary place. A single straight-line IMP+ assignment implements this rule.
The output is exact even for noncanonical input strings; the extra value is
zero for an unseen track.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZBinaryTrackFinishRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open HZBinaryTrackUpdateRAM LiteralBitEmitterRAM

/-- Register value before the equivalence to the public decoder is used. -/
def finishedTrackArithmetic (st : BinaryScanState) : ℕ :=
  st.value + bitWord st.seen * bitWord st.lastZero * st.place

/-- The scan state of an empty stream is the only state with `seen = false`. -/
theorem binaryScanState_unseen_zero (bits : List Bool)
    (h : (binaryScanState bits).seen = false) :
    (binaryScanState bits).value = 0 := by
  have hi := binaryScanState_invariant bits
  cases bits with
  | nil => rfl
  | cons b rest =>
      have hs := hi.2.2.2
      simp at hs
      simp [h] at hs

/-- The arithmetic expression is the exact Mathlib-compatible finalizer
for any genuine forward-scan state. -/
theorem finishedTrackArithmetic_eq
    (bits : List Bool) :
    finishedTrackArithmetic (binaryScanState bits) =
      finishBinaryScan (binaryScanState bits) := by
  by_cases hs : (binaryScanState bits).seen = true
  · cases hl : (binaryScanState bits).lastZero <;>
      simp [finishedTrackArithmetic, finishBinaryScan,
        hs, hl, bitWord]
  · have hfalse : (binaryScanState bits).seen = false := by
      cases hseen : (binaryScanState bits).seen <;>
        simp_all
    have hv := binaryScanState_unseen_zero bits hfalse
    simp [finishedTrackArithmetic, finishBinaryScan,
      hfalse, hv, bitWord]

/-- Fixed IMP+ assignment of the finished natural value. -/
def finishTrack (name : String) : Com :=
  .assign (name ++ ".decoded")
    (.add (.var (name ++ ".value"))
      (.mul
        (.mul (.var (name ++ ".seen"))
          (.var (name ++ ".lastZero")))
        (.var (name ++ ".place"))))

/-- The finalizer costs eight IMP+ expression nodes plus assignment. Its
register bound is supplied by `TrackFits` from the complete entry scan. -/
theorem finishTrack_spec
    (B : ℕ) (name : String) (st : BinaryScanState)
    (hB : 1 < B)
    (hfit : st.value + st.place < B) :
    Spec B
      (fun σ => RepresentsTrack name st σ)
      (finishTrack name)
      (fun σ τ =>
        τ.vars (name ++ ".decoded") =
          finishedTrackArithmetic st ∧
        RepresentsTrack name st τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      8 := by
  intro σ hstate
  rcases hstate with ⟨hvalue, hplace, hlast, hseen⟩
  have hvB : st.value < B := by omega
  have hpB : st.place < B := by omega
  have hsB : bitWord st.seen < B := by
    cases st.seen <;> simp [bitWord] <;> omega
  have hlB : bitWord st.lastZero < B := by
    cases st.lastZero <;> simp [bitWord] <;> omega
  have hproductB :
      bitWord st.seen * bitWord st.lastZero < B := by
    cases st.seen <;> cases st.lastZero <;>
      simp [bitWord] <;> omega
  have hweightedB :
      bitWord st.seen * bitWord st.lastZero * st.place < B := by
    cases st.seen <;> cases st.lastZero <;>
      simp [bitWord] <;> omega
  have hfinishedB : finishedTrackArithmetic st < B := by
    cases hs : st.seen <;> cases hl : st.lastZero <;>
      simp [finishedTrackArithmetic, bitWord, hs, hl] <;> omega
  have hValueEval : (Expr.var (name ++ ".value")).evalB B σ = some st.value := by
    simpa only [hvalue] using
      (evalB_var (B := B) (σ := σ) (x := name ++ ".value")
        (by simpa only [hvalue] using hvB))
  have hSeenEval : (Expr.var (name ++ ".seen")).evalB B σ =
      some (bitWord st.seen) := by
    simpa only [hseen] using
      (evalB_var (B := B) (σ := σ) (x := name ++ ".seen")
        (by simpa only [hseen] using hsB))
  have hLastEval : (Expr.var (name ++ ".lastZero")).evalB B σ =
      some (bitWord st.lastZero) := by
    simpa only [hlast] using
      (evalB_var (B := B) (σ := σ) (x := name ++ ".lastZero")
        (by simpa only [hlast] using hlB))
  have hPlaceEval : (Expr.var (name ++ ".place")).evalB B σ = some st.place := by
    simpa only [hplace] using
      (evalB_var (B := B) (σ := σ) (x := name ++ ".place")
        (by simpa only [hplace] using hpB))
  have hProductEval :
      (Expr.mul (.var (name ++ ".seen")) (.var (name ++ ".lastZero"))).evalB B σ =
        some (bitWord st.seen * bitWord st.lastZero) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hSeenEval hLastEval
        (by simpa only [Bop.apply_mul] using hproductB))
  have hWeightedEval :
      (Expr.mul (.mul (.var (name ++ ".seen")) (.var (name ++ ".lastZero")))
        (.var (name ++ ".place"))).evalB B σ =
          some (bitWord st.seen * bitWord st.lastZero * st.place) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hProductEval hPlaceEval
        (by simpa only [Bop.apply_mul] using hweightedB))
  have heval :
      (Expr.add (.var (name ++ ".value"))
        (.mul
          (.mul (.var (name ++ ".seen"))
            (.var (name ++ ".lastZero")))
          (.var (name ++ ".place")))).evalB B σ =
          some (finishedTrackArithmetic st) := by
    simpa only [Bop.apply_add, finishedTrackArithmetic] using
      (evalB_bin (op := .add) hValueEval hWeightedEval
        (by simpa only [Bop.apply_add, finishedTrackArithmetic] using hfinishedB))
  let τ := σ.setVar (name ++ ".decoded")
    (finishedTrackArithmetic st)
  have hr : Run B (finishTrack name) σ τ 8 := by
    simpa [finishTrack, τ, Expr.size] using
      Run.assign heval
  refine ⟨τ, hr, ?_, ?_, ?_, ?_⟩
  · simp [τ]
  · unfold RepresentsTrack
    simp [τ, Env.setVar, hvalue, hplace,
      hlast, hseen]
  · rfl
  · rfl

/-- The two finalizer commands do not write one another's track registers.
This combined theorem exposes both public natural decoder outputs. -/
def finishRationalTracks : Com :=
  .seq (finishTrack "hz.num") (finishTrack "hz.den")

theorem finishRationalTracks_spec
    (B : ℕ) (symbols : List (Bool ⊕ Bool))
    (hB : 1 < B)
    (hfit :
      (rationalTrackState symbols).numerator.value +
        (rationalTrackState symbols).numerator.place < B ∧
      (rationalTrackState symbols).denominator.value +
        (rationalTrackState symbols).denominator.place < B) :
    Spec B
      (fun σ =>
        RepresentsTrack "hz.num"
          (rationalTrackState symbols).numerator σ ∧
        RepresentsTrack "hz.den"
          (rationalTrackState symbols).denominator σ)
      finishRationalTracks
      (fun σ τ =>
        τ.vars "hz.num.decoded" =
          decodeNaturalBits
            (symbols.filterMap Sum.getLeft?) ∧
        τ.vars "hz.den.decoded" =
          decodeNaturalBits
            (symbols.filterMap Sum.getRight?) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      16 := by
  intro σ ⟨hnum, hden⟩
  obtain ⟨υ, hnumRun, hnumDecoded,
    _, hinpυ, houtυ⟩ :=
    finishTrack_spec B "hz.num"
      (rationalTrackState symbols).numerator
      hB hfit.1 σ hnum
  have hdenυ : RepresentsTrack "hz.den"
      (rationalTrackState symbols).denominator υ := by
    exact HZTaggedSymbolInputRAM.representsTrack_frame
      hnumRun (by decide) (by decide)
      (by decide) (by decide) hden
  obtain ⟨τ, hdenRun, hdenDecoded,
    _, hinpτ, houtτ⟩ :=
    finishTrack_spec B "hz.den"
      (rationalTrackState symbols).denominator
      hB hfit.2 υ hdenυ
  have hnumτ : τ.vars "hz.num.decoded" =
      υ.vars "hz.num.decoded" :=
    hdenRun.frame_var "hz.num.decoded" (by decide)
  have hnumSource :
      finishedTrackArithmetic
        (rationalTrackState symbols).numerator =
        decodeNaturalBits
          (symbols.filterMap Sum.getLeft?) := by
    rw [rationalTrackState_numerator,
      finishedTrackArithmetic_eq,
      finishBinaryScan_eq_decodeNaturalBits]
  have hdenSource :
      finishedTrackArithmetic
        (rationalTrackState symbols).denominator =
        decodeNaturalBits
          (symbols.filterMap Sum.getRight?) := by
    rw [rationalTrackState_denominator,
      finishedTrackArithmetic_eq,
      finishBinaryScan_eq_decodeNaturalBits]
  have hrun : Run B finishRationalTracks σ τ 16 := by
    simpa [finishRationalTracks] using (hnumRun.seq hdenRun)
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_⟩
  · apply hnumτ.trans
    simpa only [String.reduceAppend] using hnumDecoded.trans hnumSource
  · simpa only [String.reduceAppend] using hdenDecoded.trans hdenSource
  · exact hinpτ.trans hinpυ
  · exact houtτ.trans houtυ

end HZBinaryTrackFinishRAM
end FairDivision.FE.Hardness
