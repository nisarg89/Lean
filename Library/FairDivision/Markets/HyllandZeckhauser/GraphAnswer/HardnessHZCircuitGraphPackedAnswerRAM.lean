import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZCircuitGraphTailRAM
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerFrameCopyRAM
import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGraphWordAnswerInitialRAM
import Mathlib.Tactic

/-!
# Circuit gadget graph word packed with the HZ answer frame

The safe circuit graph producer emits the public graph bits and preserves
the following HZ answer frame. The fixed frame copier appends that frame
to the graph output. Thus its output is exactly the unframed payload
expected by the graph-word HZ answer transducer; the receiving physical
machine adds its usual single length word around this payload.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGraphPackedAnswerRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitSafePhysicalGraphRAM CircuitSafeGraphTailRAM
open HZAnswerFrameCopyRAM HZGraphWordPreprocessorRAM

/-- One fixed circuit-side command; no circuit or answer literal appears
in its syntax. -/
def safeCircuitGraphAndHZProgram : Com :=
  .seq safeCircuitGraphProgram copyFramedHZAnswer

/-- The exact numeric payload to be handed to the fixed graph-word HZ
answer decoder. -/
def circuitGraphHZPayload
    {n m : ℕ} (C : PureCircuit n m)
    (bits : List Bool) : List ℕ :=
  bitWords (thresholdGraphBits
    (thresholdGraphOfPureCircuit C)) ++
    (bits.length :: bitWords bits)

theorem circuitGraphHZPayload_eq_graphPayload
    {n m : ℕ} (C : PureCircuit n m)
    (bits : List Bool) :
    circuitGraphHZPayload C bits =
      graphHZPhysicalPayload
        (thresholdGraphOfPureCircuit C) bits := rfl

/-- The full input payload is the canonical circuit word followed by the
framed HZ answer. Its physical first cell is this payload's length. -/
def circuitHZInputPayload
    {n m : ℕ} (C : PureCircuit n m)
    (bits : List Bool) : List ℕ :=
  bitWords (pureCircuitBits C) ++
    (bits.length :: bitWords bits)

/-- Exact graph-plus-answer output on every canonical circuit and every
Boolean HZ answer word, including malformed rational answer records. -/
theorem safeCircuitGraphAndHZProgram_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (bits : List Bool)
    (hB : 4 < B)
    (hbinN : 2 ^ (Nat.size n + 1) < B)
    (hbinM : 2 ^ (Nat.size m + 1) < B)
    (hfullB : (circuitHZInputPayload C bits).length < B)
    (hsizeB : n + m * 4 < B)
    (hsquareB :
      (n + m * 4) * (n + m * 4) < B)
    (hindexB :
      (thresholdCircuitEdgeIndexList C).length < B)
    (hbinaryWire : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hsquareWire : ∀ k < n,
      k * k + k + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (circuitHZInputPayload C bits).length ::
            circuitHZInputPayload C bits ∧
        σ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) * (n + m * 4)) 0 ∧
        σ.InpBounded B)
      safeCircuitGraphAndHZProgram
      (fun σ τ =>
        τ.out = σ.out ++ circuitGraphHZPayload C bits ∧
        τ.inp = [])
      (safeCircuitGraphCost n m
        (thresholdCircuitEdgeIndexList C).length +
        (11 * bits.length + 9)) := by
  intro σ hpre
  obtain ⟨υ, hrGraph, houtGraph, hinGraph⟩ :=
    (safeCircuitGraphProgram_canonical_withTail
      C (bits.length :: bitWords bits)
      hB hbinN hbinM
      (by simpa [circuitHZInputPayload] using hfullB)
      hsizeB hsquareB hindexB
      hbinaryWire hsquareWire)
      σ (by simpa [circuitHZInputPayload] using hpre)
  have hbitsB : bits.length < B := by
    have h := hfullB
    simp [circuitHZInputPayload, bitWords,
      List.map_append, List.length_append] at h
    omega
  obtain ⟨τ, hrCopy, houtCopy, hinCopy⟩ :=
    (copyFramedHZAnswer_spec B bits
      (by omega) hbitsB) υ hinGraph
  refine ⟨τ, ?_, ?_, hinCopy⟩
  · simpa [safeCircuitGraphAndHZProgram,
      Nat.add_assoc] using hrGraph.seq hrCopy
  · rw [houtCopy, houtGraph]
    simp [circuitGraphHZPayload, List.append_assoc]

/-- The two physical stages meet at precisely the same numeric payload.
This equality is the semantic tape connector for the later uniform TM2
composition. -/
theorem packedCircuitOutput_is_decoderInput
    {n m : ℕ} (C : PureCircuit n m)
    (bits : List Bool) :
    circuitGraphHZPayload C bits =
      graphHZPhysicalPayload
        (thresholdGraphOfPureCircuit C) bits :=
  circuitGraphHZPayload_eq_graphPayload C bits

end CircuitGraphPackedAnswerRAM
end FairDivision.FE.Hardness
