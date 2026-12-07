import Algorithms.Complexity.BooleanCircuits.HardnessBooleanBitIOCoreTM2
import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerPairFrameTM2
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZNumericToBooleanTM2
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Mathlib.Tactic

/-!
# Literal Boolean pair frames and their public serializer

The existing public pair parser supplies the two component words. A fixed
literal splice removes its redundant second length cell, leaving one source
length followed by source and answer cells. The reverse direction uses the
existing self-delimiting natural-header writer and one forward interval copy.
Both machines preserve the established `offsetHZAnswerPairBits` convention.
They cover every pair of Boolean words, including empty and malformed words.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.BooleanPairFrameTM2

open LiteralBitEmitterRAM
open Lax759944.BinaryWordEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open FairDivision.Optimization.TM2HeterogeneousComposition
open FairDivision.FE.CandidateFrameSliceRAM
open Polynomial

abbrev Pair := List Bool × List Bool
abbrev WordExpr := FairDivision.Optimization.NaturalWordFrame.Expr
abbrev WordPlan := FairDivision.Optimization.NaturalWordFrame.Plan

/-- One natural source length; the answer occupies the exact remaining tail. -/
def words (p : Pair) : List ℕ := p.1.length :: bitWords p.1 ++ bitWords p.2

@[simp] theorem words_length (p : Pair) :
    (words p).length = 1 + p.1.length + p.2.length := by
  simp [words, bitWords]
  omega

def compactPlan : WordPlan :=
  [.emitSlice (.literal 0) (.add (.literal 1) (.cell 0)),
   .emitSlice (.add (.literal 2) (.cell 0))
     (.sub .length (.add (.literal 2) (.cell 0)))]

/-- The former public parser's two length cells identify two literal ranges. -/
theorem compact_valid (p : Pair) :
    FairDivision.Optimization.NaturalWordFrame.Valid
      (StrongSpernerAnswerPairFrameRAM.outputWords p) compactPlan := by
  simp [FairDivision.Optimization.NaturalWordFrame.Valid, compactPlan,
    FairDivision.Optimization.NaturalWordFrame.Piece.Valid,
    FairDivision.Optimization.NaturalWordFrame.Expr.eval,
    StrongSpernerAnswerPairFrameRAM.outputWords, bitWords]
  omega

theorem compact_output (p : Pair) :
    FairDivision.Optimization.NaturalWordFrame.output compactPlan
      (StrongSpernerAnswerPairFrameRAM.outputWords p) = words p := by
  let zs := (p.1.length :: bitWords p.1) ++ (p.2.length :: bitWords p.2)
  have hFirst : zs.take (1 + p.1.length) =
        p.1.length :: bitWords p.1 := by
    simpa [zs, bitWords, Nat.add_comm] using
      List.take_left (p.1.length :: bitWords p.1) (p.2.length :: bitWords p.2)
  have hLast : zs.drop (2 + p.1.length) = bitWords p.2 := by
    simp [zs, List.drop_append, bitWords, Nat.add_comm, Nat.add_assoc]
  have hLength : zs.length - (2 + p.1.length) = p.2.length := by
    simp only [zs, List.length_append, List.length_cons, bitWords, List.length_map]
    omega
  change zs.take (1 + p.1.length) ++
    ((zs.drop (2 + p.1.length)).take (zs.length - (2 + p.1.length)) ++ []) = words p
  rw [hFirst, hLast, hLength]
  simp [words, bitWords]

/-- Actual public Boolean pair to the compact natural-cell representation. -/
theorem parse_finitePolytime :
    FinitePolytime offsetHZAnswerPairBits (fun p => encode (words p)) (id : Pair → Pair) := by
  have hInput := encode_bits_finitePolytime offsetHZAnswerPairBits
  have hPack := StrongSpernerAnswerPairFrameTM2.finitePolytime
  have hSplice := FairDivision.Optimization.NaturalWordFrame.finitePolytime_of_valid
    StrongSpernerAnswerPairFrameRAM.outputWords words (id : Pair → Pair)
    compactPlan compact_valid compact_output
  simpa [StrongSpernerAnswerPairFrameRAM.inputWords, Function.comp_def, id] using
    finite_comp (finite_comp hInput hPack) hSplice

/-- Emit the public source-length field before the unchanged two-word payload. -/
def serializeSetup : Com :=
  .seq (.assign "hdr.v" (.get "pair.frame" (.lit 0)))
    (.seq (.assign "slice.start" (.lit 1))
      (.assign "slice.count" (.sub (.var "minor.n") (.lit 1))))

def serializeProgram : Com :=
  .seq (loadFrame "pair.frame")
    (.seq serializeSetup
      (.seq NatHeaderWriterRAM.emitNatHeader (writeSlice "pair.frame")))

theorem serialize_spec (p : Pair) (B : ℕ) (h3 : 3 < B)
    (hLen : (words p).length < B) (hWords : ∀ u ∈ words p, u < B) :
    Spec B (fun σ => σ = initEnv
      (fun name => if name = "pair.frame" then (words p).length else 0)
      ((words p).length :: words p)) serializeProgram
      (fun _ τ => τ.out = bitWords (offsetHZAnswerPairBits p))
      (100 * (words p).length + 100) := by
  let xs := words p
  have hSource : p.1.length < B := hWords _ (by simp [words])
  have hPos : 1 ≤ xs.length := by simp [xs, words]
  intro σ hInit
  obtain ⟨υ, hLoad, hAυ, _, hOυ, hNυ⟩ :=
    (loadFrame_spec B "pair.frame" xs hLen hWords) σ
      ⟨by simp [hInit, initEnv, xs], by simp [hInit, initEnv, xs]⟩
  have hSetup : Spec B (fun θ => θ.arrs "pair.frame" = xs ∧
      θ.vars "minor.n" = xs.length) serializeSetup
      (fun _ ρ => ρ.vars "hdr.v" = p.1.length ∧
        ρ.vars "slice.start" = 1 ∧ ρ.vars "slice.count" = xs.length - 1) 9 := by
    intro θ ⟨hA, hN⟩
    have hFirst : xs[0]? = some p.1.length := by simp [xs, words]
    have hMinor : θ.vars "minor.n" < B := by rw [hN]; exact hLen
    have hCount : xs.length - 1 < B := (Nat.sub_le _ _).trans_lt hLen
    run_vcg
    all_goals simp_all [serializeSetup, Bop.apply_sub]
    all_goals omega
  obtain ⟨ρ, hSet, hHeaderρ, hStartρ, hCountρ⟩ := hSetup υ ⟨hAυ, hNυ⟩
  obtain ⟨η, hHeader, hOη⟩ :=
    (NatHeaderWriterRAM.emitNatHeader_spec B p.1.length (by omega) hSource) ρ hHeaderρ
  have hAη : η.arrs "pair.frame" = xs :=
    (hHeader.frame_arr _ (by decide)).trans
      ((hSet.frame_arr _ (by decide)).trans hAυ)
  have hStartη : η.vars "slice.start" = 1 :=
    (hHeader.frame_var _ (by decide)).trans hStartρ
  have hCountη : η.vars "slice.count" = xs.length - 1 :=
    (hHeader.frame_var _ (by decide)).trans hCountρ
  have hEnd : 1 + (xs.length - 1) ≤ xs.length := by omega
  obtain ⟨τ, hSlice, hOut, _, _, _⟩ :=
    (writeSlice_spec B "pair.frame" xs 1 (xs.length - 1)
      hEnd (hEnd.trans_lt hLen) hWords) η ⟨hAη, hStartη, hCountη⟩
  refine ⟨τ, ?_, ?_⟩
  · have hSize := Lax109476Proofs.RationalSizeBounds.size_le_self p.1.length
    have hSourceLen : p.1.length ≤ xs.length := by simp [xs, words_length]; omega
    have hNum : p.1.length.size ≤ xs.length := hSize.trans hSourceLen
    have hCost : 12 * xs.length + 9 + (9 + ((40 * p.1.length.size + 22) +
        (13 * (xs.length - 1) + 6))) ≤ 100 * xs.length + 100 := by omega
    exact (hLoad.seq (hSet.seq (hHeader.seq hSlice))).mono hCost
  · change τ.out = bitWords (offsetHZAnswerPairBits p)
    have hTake : (xs.drop 1).take (xs.length - 1) = xs.drop 1 :=
      List.take_of_length_le (by simp)
    rw [hOut, hTake, hOη, hSet.out_eq (by decide), hOυ, hInit]
    simp [xs, words, initEnv, offsetHZAnswerPairBits, pureFanoutAnswerPairBits,
      bitWords, List.map_append, List.append_assoc]

/-- Numeric serialization includes the actual self-delimiting binary header. -/
theorem serialize_numeric_finitePolytime :
    FinitePolytime (fun p => encode (words p))
      (fun p => encode (bitWords (offsetHZAnswerPairBits p))) (id : Pair → Pair) := by
  apply FairDivision.FE.BoundedWordProgramTM2.finitePolytime_of_spec_outputBound
    words (fun p => bitWords (offsetHZAnswerPairBits p)) (id : Pair → Pair)
    serializeProgram
    (fun p name => if name = "pair.frame" then (words p).length else 0)
    3 (fun p => 100 * (words p).length + 100) (100 * X + 100)
  · intro p B h3 _ hLen hWords
    exact serialize_spec p B h3 hLen hWords
  · intro p
    have h := Lax759944Proofs.Encoding.length_le_bitSize (words p)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 100 h) 100

/-- Compact natural cells to the unchanged public Boolean pair convention. -/
theorem serialize_finitePolytime :
    FinitePolytime (fun p => encode (words p)) offsetHZAnswerPairBits (id : Pair → Pair) := by
  simpa [Function.comp_def, id] using finite_comp serialize_numeric_finitePolytime
    (decode_bits_finitePolytime offsetHZAnswerPairBits)

end FairDivision.FE.Hardness.BooleanPairFrameTM2
