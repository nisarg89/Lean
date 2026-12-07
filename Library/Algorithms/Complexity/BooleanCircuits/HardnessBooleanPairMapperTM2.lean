import Algorithms.Complexity.BooleanCircuits.HardnessBooleanPairFrameTM2
import FairDivision.Computation.Optimization.Convexity.TypedContextCall
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import Mathlib.Tactic

/-!
# Finite Boolean pair maps retaining literal source context

These adapters apply a supplied actual finite routine to the first component,
or compute a reply while retaining the original first component. Their only
work is reading, copying, and writing literal frames. A leading physical
length cell records the boundary between the retained input and the actual
subroutine reply; no predicted reply length or parsing oracle is supplied.
All component lengths and ranges are proved from those actual tape identities.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.BooleanPairMapperTM2

open BooleanPairFrameTM2 LiteralBitEmitterRAM
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open FairDivision.Optimization.TM2HeterogeneousComposition
open FairDivision.Optimization.NaturalWordFrame

/-- The input boundary survives the supplied routine as an ordinary cell. -/
def contextWords (p : Pair) : List ℕ := (words p).length :: words p

def lengthPlan : Plan := [.emitWord .length, .emitSlice (.literal 0) .length]

theorem context_finitePolytime :
    FinitePolytime (fun p => encode (words p))
      (fun p => encode (contextWords p)) (id : Pair → Pair) := by
  apply finitePolytime_of_valid words contextWords (id : Pair → Pair) lengthPlan
  · intro p
    simp [Valid, lengthPlan, Piece.Valid, Expr.eval]
  · intro p
    simp [output, lengthPlan, Piece.output, Expr.eval, contextWords]

def firstPlan : Plan := [.emitSlice (.literal 2) (.cell 1)]

theorem first_numeric_finitePolytime :
    FinitePolytime (fun p => encode (contextWords p))
      (fun p => encode (bitWords p.1)) (id : Pair → Pair) := by
  apply finitePolytime_of_valid contextWords (fun p => bitWords p.1)
    (id : Pair → Pair) firstPlan
  · intro p
    simp [Valid, firstPlan, Piece.Valid, Expr.eval, contextWords, words, bitWords]
    omega
  · intro p
    simp [output, firstPlan, Piece.output, Expr.eval, contextWords, words,
      bitWords, List.take_append, List.take_length]

theorem first_bits_finitePolytime :
    FinitePolytime (fun p => encode (contextWords p))
      (id : List Bool → List Bool) Prod.fst := by
  have h := finite_comp first_numeric_finitePolytime (decode_bits_finitePolytime Prod.fst)
  exact finiteChangeOutput h (fun _ => rfl)

/-- Retained input followed by the real new first word. -/
def mappedContext (f : List Bool → List Bool) (p : Pair) : List ℕ :=
  contextWords p ++ bitWords (f p.1)

def mapFirst (f : List Bool → List Bool) (p : Pair) : Pair := (f p.1, p.2)

/-- Reply boundary is `1+cell 0`; the old answer starts at `2+cell 1`. -/
def mapFirstPlan : Plan :=
  [.emitWord (.sub .length (.add (.literal 1) (.cell 0))),
   .emitSlice (.add (.literal 1) (.cell 0))
     (.sub .length (.add (.literal 1) (.cell 0))),
   .emitSlice (.add (.literal 2) (.cell 1))
     (.sub (.cell 0) (.add (.literal 1) (.cell 1)))]

theorem mapFirst_valid (f : List Bool → List Bool) (p : Pair) :
    Valid (mappedContext f p) mapFirstPlan := by
  simp [Valid, mapFirstPlan, Piece.Valid, Expr.eval, mappedContext,
    contextWords, words, bitWords, List.getD_eq_getElem?_getD]
  omega

private theorem context_append_reply (p : Pair) (reply : List ℕ) :
    let z := contextWords p ++ reply
    z.drop (1 + (words p).length) = reply ∧
      z.length - (1 + (words p).length) = reply.length := by
  have hLength : (contextWords p).length = 1 + (words p).length := by
    simp [contextWords, Nat.add_comm]
  rw [← hLength]
  simp

theorem mapFirst_output (f : List Bool → List Bool) (p : Pair) :
    output mapFirstPlan (mappedContext f p) = words (mapFirst f p) := by
  let r := bitWords (f p.1)
  let z := mappedContext f p
  obtain ⟨hReply, hLength⟩ := context_append_reply p r
  change z.drop (1 + (words p).length) = r at hReply
  change z.length - (1 + (words p).length) = r.length at hLength
  have hAnswer : (contextWords p).drop (2 + p.1.length) = bitWords p.2 := by
    simp [contextWords, words, bitWords, List.drop_append, Nat.add_comm, Nat.add_assoc]
  have hBound : 2 + p.1.length ≤ (contextWords p).length := by
    simp only [contextWords, List.length_cons, words_length]
    omega
  have hTail : z.drop (2 + p.1.length) = bitWords p.2 ++ r := by
    change ((contextWords p) ++ r).drop (2 + p.1.length) = _
    rw [List.drop_append, hAnswer, Nat.sub_eq_zero_of_le hBound, List.drop_zero]
  have hAnswerLength : (words p).length - (1 + p.1.length) = (bitWords p.2).length := by
    simp only [words_length, bitWords, List.length_map]
    omega
  change [z.length - (1 + (words p).length)] ++
    ((z.drop (1 + (words p).length)).take (z.length - (1 + (words p).length)) ++
      ((z.drop (2 + p.1.length)).take ((words p).length - (1 + p.1.length)) ++ [])) =
    words (mapFirst f p)
  rw [hReply, hLength, hTail, hAnswerLength, List.take_left, List.take_length]
  simp [words, mapFirst, r, bitWords]

/-- Apply an actual finite word routine to the source and preserve the entire
answer word. All private alphabets are retained through the two frame copies. -/
theorem mapFirst_numeric_finitePolytime (f : List Bool → List Bool)
    (hf : FinitePolytime (id : List Bool → List Bool) id f) :
    FinitePolytime (fun p => encode (words p))
      (fun p => encode (words p)) (mapFirst f) := by
  have hBool := finite_comp first_bits_finitePolytime hf
  have hNumeric := finite_comp hBool HZBooleanToNumericTM2.booleanToNumeric_finitePolytime
  have hReply : FinitePolytime (fun p => encode (contextWords p)) encode
      (fun p : Pair => bitWords (f p.1)) :=
    finiteChangeOutput hNumeric (fun _ => rfl)
  have hRetain := FairDivision.Optimization.TypedContextCall.finitePolytime_words
    contextWords (fun p => bitWords (f p.1)) hReply
  have hSplice := finitePolytime_of_valid (mappedContext f) words (mapFirst f)
    mapFirstPlan (mapFirst_valid f) (mapFirst_output f)
  simpa [mappedContext, Function.comp_def, id] using
    finite_comp (finite_comp context_finitePolytime hRetain) hSplice

/-- Public pair version, preserving the existing self-delimiting codec. -/
theorem mapFirst_public_finitePolytime (f : List Bool → List Bool)
    (hf : FinitePolytime (id : List Bool → List Bool) id f) :
    FinitePolytime offsetHZAnswerPairBits offsetHZAnswerPairBits (mapFirst f) := by
  simpa [Function.comp_def, id] using finite_comp
    (finite_comp parse_finitePolytime (mapFirst_numeric_finitePolytime f hf))
    serialize_finitePolytime

/-- Strip only the extra context-length cell before running a supplied routine. -/
def peelPlan : Plan :=
  [.emitSlice (.literal 1) (.sub .length (.literal 1))]

theorem peel_finitePolytime {α : Type} (pair : α → Pair) :
    FinitePolytime (fun a => encode (contextWords (pair a)))
      (fun a => encode (words (pair a))) (id : α → α) := by
  apply finitePolytime_of_valid (contextWords ∘ pair) (words ∘ pair)
    (id : α → α) peelPlan
  · intro a
    simp [Valid, peelPlan, Piece.Valid, Expr.eval, contextWords] <;> omega
  · intro a
    simp [output, peelPlan, Piece.output, Expr.eval, contextWords]

/-- Keep original source length and source bits, then the actual fresh reply. -/
def retainFirstPlan : Plan :=
  [.emitWord (.cell 1), .emitSlice (.literal 2) (.cell 1),
   .emitSlice (.add (.literal 1) (.cell 0))
     (.sub .length (.add (.literal 1) (.cell 0)))]

def retainedReply {α : Type} (pair : α → Pair) (reply : α → List Bool) (a : α) : List ℕ :=
  contextWords (pair a) ++ bitWords (reply a)

theorem retainFirst_valid {α : Type} (pair : α → Pair) (reply : α → List Bool) (a : α) :
    Valid (retainedReply pair reply a) retainFirstPlan := by
  simp [Valid, retainFirstPlan, Piece.Valid, Expr.eval, retainedReply,
    contextWords, words, bitWords, List.getD_eq_getElem?_getD]
  omega

theorem retainFirst_output {α : Type} (pair : α → Pair) (reply : α → List Bool) (a : α) :
    output retainFirstPlan (retainedReply pair reply a) = words ((pair a).1, reply a) := by
  let p := pair a
  let r := bitWords (reply a)
  let z := retainedReply pair reply a
  obtain ⟨hReply, hLength⟩ := context_append_reply p r
  change z.drop (1 + (words p).length) = r at hReply
  change z.length - (1 + (words p).length) = r.length at hLength
  have hFirst : (z.drop 2).take p.1.length = bitWords p.1 := by
    have hDrop : z.drop 2 = (bitWords p.1 ++ bitWords p.2) ++ r := by
      simp only [z, p, r, retainedReply, contextWords, words, List.cons_append,
        List.drop_succ_cons, List.drop_zero]
    rw [hDrop, List.append_assoc]
    simpa [bitWords] using List.take_left (bitWords p.1) (bitWords p.2 ++ r)
  change [p.1.length] ++
    ((z.drop 2).take p.1.length ++
      ((z.drop (1 + (words p).length)).take (z.length - (1 + (words p).length)) ++ [])) =
    words (p.1, reply a)
  rw [hFirst, hReply, hLength, List.take_length]
  simp [words, r]

/-- A routine may depend on both words and arbitrary erased promises; this
wrapper returns the original first word paired with its actual Boolean reply. -/
theorem retainFirst_numeric_finitePolytime {α : Type}
    (pair : α → Pair) (reply : α → List Bool)
    (hReply : FinitePolytime (fun a => encode (words (pair a)))
      (id : List Bool → List Bool) reply) :
    FinitePolytime (fun a => encode (words (pair a)))
      (fun a => encode (words ((pair a).1, reply a))) (id : α → α) := by
  have hPeel := peel_finitePolytime pair
  have hFresh := finite_comp (finite_comp hPeel hReply)
    HZBooleanToNumericTM2.booleanToNumeric_finitePolytime
  have hFreshWords : FinitePolytime (fun a => encode (contextWords (pair a))) encode
      (fun a => bitWords (reply a)) := finiteChangeOutput hFresh (fun _ => rfl)
  have hRetain := FairDivision.Optimization.TypedContextCall.finitePolytime_words
    (fun a => contextWords (pair a)) (fun a => bitWords (reply a)) hFreshWords
  have hSplice := finitePolytime_of_valid (retainedReply pair reply)
    (fun a => words ((pair a).1, reply a)) (id : α → α) retainFirstPlan
    (retainFirst_valid pair reply) (retainFirst_output pair reply)
  have hContext : FinitePolytime (fun a => encode (words (pair a)))
      (fun a => encode (contextWords (pair a))) (id : α → α) :=
    finiteChangeOutput (finiteReindex context_finitePolytime pair) (fun _ => rfl)
  exact finiteChangeOutput (finite_comp (finite_comp hContext hRetain) hSplice) (fun _ => rfl)

/-- Public typed pair wrapper, without any hypothesis on the accepted answer
other than those already in the supplied routine's canonical typed domain. -/
theorem retainFirst_public_finitePolytime {α : Type}
    (pair : α → Pair) (reply : α → List Bool)
    (hReply : FinitePolytime (fun a => offsetHZAnswerPairBits (pair a))
      (id : List Bool → List Bool) reply) :
    FinitePolytime (fun a => offsetHZAnswerPairBits (pair a))
      (fun a => offsetHZAnswerPairBits ((pair a).1, reply a)) (id : α → α) := by
  have hSerializeInput : FinitePolytime (fun a => encode (words (pair a)))
      (fun a => offsetHZAnswerPairBits (pair a)) (id : α → α) :=
    finiteChangeOutput (finiteReindex serialize_finitePolytime pair) (fun _ => rfl)
  have hNumericReply := finite_comp hSerializeInput hReply
  have hRetain := retainFirst_numeric_finitePolytime pair reply hNumericReply
  have hParse : FinitePolytime (fun a => offsetHZAnswerPairBits (pair a))
      (fun a => encode (words (pair a))) (id : α → α) :=
    finiteChangeOutput (finiteReindex parse_finitePolytime pair) (fun _ => rfl)
  let result (a : α) : Pair := ((pair a).1, reply a)
  have hSerializeOutput : FinitePolytime (fun a => encode (words (result a)))
      (fun a => offsetHZAnswerPairBits (result a)) (id : α → α) :=
    finiteChangeOutput (finiteReindex serialize_finitePolytime result) (fun _ => rfl)
  exact finite_comp (finite_comp hParse hRetain) hSerializeOutput

end FairDivision.FE.Hardness.BooleanPairMapperTM2
