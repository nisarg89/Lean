import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateOperandCanonicalRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerThreeBitGateTagRAM
import Mathlib.Tactic

/-!
# One complete physical StrongSperner Boolean gate record

A fixed command reads three tag bits, parses zero, one, or two unary
operands, and stores a numeric row in the raw gate arrays. The row is
exactly the typed gate in the public source codec.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerRawGateRecordRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerUnaryInputCodec
open StrongSpernerThreeBitGateTagRAM
open StrongSpernerRawGateArraysRAM
open StrongSpernerGateOperandsRAM
open StrongSpernerGateOperandCanonicalRAM

/-- Three explicit tag bits extracted from the public kind code. -/
def gateTag0 {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) : Bool :=
  decide (4 ≤ boolKind g)
def gateTag1 {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) : Bool :=
  decide (boolKind g % 4 ≥ 2)
def gateTag2 {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) : Bool :=
  decide (boolKind g % 2 = 1)

theorem threeTagValue_of_gate
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) :
    threeTagValue (gateTag0 g) (gateTag1 g)
      (gateTag2 g) = boolKind g := by
  cases g with
  | input _ => rfl
  | constant b =>
      cases b <;>
        norm_num [gateTag0, gateTag1, gateTag2,
          threeTagValue, boolKind, bitWord]
  | negate _ =>
      norm_num [gateTag0, gateTag1, gateTag2,
        threeTagValue, boolKind, bitWord]
  | conj _ _ =>
      norm_num [gateTag0, gateTag1, gateTag2,
        threeTagValue, boolKind, bitWord]
  | disj _ _ =>
      norm_num [gateTag0, gateTag1, gateTag2,
        threeTagValue, boolKind, bitWord]
  | exclusiveOr _ _ =>
      norm_num [gateTag0, gateTag1, gateTag2,
        threeTagValue, boolKind, bitWord]

/-- The gate codec is precisely tag bits followed by operand bits. -/
theorem boolGateBits_split
    {inputs gates : ℕ}
    (g : FairDivision.FE.BoolGate inputs gates) :
    boolGateBits g =
      [gateTag0 g, gateTag1 g, gateTag2 g] ++
        boolOperandBits g := by
  exact boolGateBits_tag_operands g

/-- One fixed source-gate record program. -/
def readAndStoreRawGateRecord : Com :=
  .seq readThreeBitGateTag
    (.seq readGateOperands storeRawGateTriple)

/-- A genuine public gate record fills one exact row in the raw
numeric arrays, at cost linear in its unary operand word length. -/
theorem readAndStoreRawGateRecord_spec
    {N M gates B : ℕ}
    (C : StrongSpernerCircuit N M gates)
    (i : Fin gates) (tail : List ℕ)
    (hB : 8 < B)
    (hinputs : N * Nat.size M < B)
    (hgates : gates < B)
    (hlength :
      (bitWords (boolGateBits (C.circuit.gate i)) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "raw.gate.i" = i.val ∧
        RawGatePrefixes C i.val σ ∧
        σ.inp =
          bitWords (boolGateBits (C.circuit.gate i)) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (boolGateBits (C.circuit.gate i)) ++
            tail).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readAndStoreRawGateRecord
      (fun σ τ =>
        RawGatePrefixes C (i.val + 1) τ ∧
        τ.vars "raw.gate.i" = i.val ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (500 * ((boolGateBits (C.circuit.gate i)).length + 1) +
        100) := by
  intro σ ⟨hcursor, hprefix, hin, hremaining,
    hvalid, hbounded⟩
  let gate := C.circuit.gate i
  let a := gateTag0 gate
  let b := gateTag1 gate
  let c := gateTag2 gate
  let suffix := boolOperandBits gate
  have hsplit : bitWords (boolGateBits gate) ++ tail =
      bitWord a :: bitWord b :: bitWord c ::
        (bitWords suffix ++ tail) := by
    simp [boolGateBits_split, bitWords,
      List.map_append, a, b, c, suffix,
      List.append_assoc]
  have htagLength :
      (bitWord a :: bitWord b :: bitWord c ::
        (bitWords suffix ++ tail)).length < B := by
    rw [← hsplit]
    exact hlength
  have hsuffixLength :
      (bitWords suffix ++ tail).length < B := by
    simp only [List.length_cons] at htagLength
    omega
  obtain ⟨υ, hrTag, hkindυ, hinυ,
    hremυ, hvalidυ, hboundedυ, houtυ⟩ :=
    (readThreeBitGateTag_spec B a b c
      (bitWords suffix ++ tail) hB htagLength) σ
      ⟨by simpa [gate, hsplit] using hin,
        by simpa [gate, hsplit] using hremaining,
        hvalid, hbounded⟩
  have hkind : υ.vars "source.kind" = boolKind gate := by
    rw [hkindυ]
    exact threeTagValue_of_gate gate
  obtain ⟨θ, hrOperand, hkindθ, harg0θ,
    harg1θ, hinθ, hremθ,
    hvalidθ, hboundedθ, houtθ⟩ :=
    (readGateOperands_canonical gate tail hB
      hinputs hgates hsuffixLength) υ
      ⟨hkind, by simpa [suffix] using hinυ,
        by simpa [suffix] using hremυ,
        hvalidυ, hboundedυ⟩
  have hcursorθ : θ.vars "raw.gate.i" = i.val := by
    rw [hrOperand.frame_var "raw.gate.i" (by decide),
      hrTag.frame_var "raw.gate.i" (by decide)]
    exact hcursor
  have hprefixθ : RawGatePrefixes C i.val θ := by
    have hArrOperand : θ.arrs = υ.arrs :=
      hrOperand.frame_arrs_eqOn (by decide)
    have hArrTag : υ.arrs = σ.arrs :=
      hrTag.frame_arrs_eqOn (by decide)
    simpa [RawGatePrefixes, hArrOperand, hArrTag]
      using hprefix
  have hready : RawGateRegisters C i θ :=
    ⟨hcursorθ, hkindθ, harg0θ, harg1θ⟩
  obtain ⟨τ, hrStore, hprefixτ,
    hregisterτ, hinτ, houtStore⟩ :=
    (storeRawGateTriple_spec C i (by omega) hinputs hgates)
      θ ⟨hready, hprefixθ⟩
  have hremainingτ : τ.vars "input.remaining" =
      tail.length := by
    rw [hrStore.frame_var "input.remaining" (by decide)]
    exact hremθ
  have hvalidτ : τ.vars "input.valid" = 1 := by
    rw [hrStore.frame_var "input.valid" (by decide)]
    exact hvalidθ
  have hboundedτ : τ.InpBounded B :=
    hrStore.inpBounded hboundedθ
  have hbitsLength : suffix.length ≤
      (boolGateBits gate).length := by
    rw [boolGateBits_split, List.length_append]
    simp only [List.length_cons, List.length_nil]
    dsimp only [suffix]
    omega
  refine ⟨τ, ?_, hprefixτ, hregisterτ.1,
    hinτ.trans hinθ, hremainingτ,
    hvalidτ, hboundedτ, ?_⟩
  · have hr := hrTag.seq (hrOperand.seq hrStore)
    simpa [readAndStoreRawGateRecord, gate] using
      hr.mono (by
        dsimp [operandRecordBudget, suffix, gate] at hbitsLength ⊢
        omega)
  · exact houtStore.trans (houtθ.trans houtυ)

end StrongSpernerRawGateRecordRAM
end FairDivision.FE.Hardness
