import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZCircuitGraphTailDimensionsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafePhysicalGraphRAM
import Mathlib.Tactic

/-!
# Canonical circuit gadget graph producer with answer tail

The safe graph producer consumes only the canonical circuit field.
An arbitrary following numeric suffix is preserved on input, while
its output is exactly the public graph word. The suffix can then be
copied to output as the HZ answer frame.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGraphTailRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitSafeGraphTailDimensionsRAM
open CircuitSafePhysicalGraphRAM
open CircuitToGraphRAM CircuitGraphEmitRAM

theorem safeCircuitGraphProgram_canonical_withTail
    {n m B : ℕ} (C : PureCircuit n m)
    (tail : List ℕ)
    (hB : 4 < B)
    (hbinN : 2 ^ (Nat.size n + 1) < B)
    (hbinM : 2 ^ (Nat.size m + 1) < B)
    (hfullB :
      (bitWords (pureCircuitBits C) ++ tail).length < B)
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
          (bitWords (pureCircuitBits C) ++ tail).length ::
            (bitWords (pureCircuitBits C) ++ tail) ∧
        σ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 ∧
        σ.InpBounded B)
      safeCircuitGraphProgram
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) ∧
        τ.inp = tail)
      (safeCircuitGraphCost n m
        (thresholdCircuitEdgeIndexList C).length) := by
  intro σ ⟨hin, hindices, hgraph, hbounded⟩
  obtain ⟨υ, hrHeader, hnυ, hmυ,
    hsizeυ, hcountυ, hinυ,
    hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeGraphDimensions_canonical_withTail C tail
      hB hbinN hbinM hfullB
      hsizeB hsquareB)
      σ ⟨hin, hbounded⟩
  have hindicesυ :
      υ.arrs "edge.indices" =
        List.replicate
          (thresholdCircuitEdgeIndexList C).length 0 := by
    rw [hrHeader.frame_arr "edge.indices"
      (by decide)]
    exact hindices
  have hgraphυ :
      υ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) * (n + m * 4)) 0 := by
    rw [hrHeader.frame_arr "graph.edges"
      (by decide)]
    exact hgraph
  have hbuildPre :
      υ.vars "gate.count" = m ∧
      υ.vars "circuit.n" = n ∧
      υ.vars "graph.size" = n + m * 4 ∧
      υ.arrs "edge.indices" =
        List.replicate
          (thresholdCircuitEdgeIndexList C).length 0 ∧
      υ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 ∧
      υ.inp =
        bitWords
          (pureGateTableBits n m C.gate) ++ tail := by
    simpa using
      (show υ.vars "gate.count" = m ∧
        υ.vars "circuit.n" = n ∧
        υ.vars "graph.size" = n + m * 4 ∧
        υ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        υ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 ∧
        υ.inp =
          bitWords
            (pureGateTableBits n m C.gate) ++ tail from
        ⟨hmυ, hnυ, hsizeυ,
          hindicesυ, hgraphυ, hinυ⟩)
  obtain ⟨θ, hrBuild, hgraphθ,
    hinθ, houtθ⟩ :=
    (buildCircuitGraph_spec C tail
      hB (by omega) hsizeB hsquareB
      hindexB hbinaryWire hsquareWire)
      υ hbuildPre
  have hsizeθ :
      θ.vars "graph.size" =
        n + m * 4 := by
    rw [hrBuild.frame_var "graph.size"
      (by decide)]
    exact hsizeυ
  have hcountθ :
      θ.vars "graph.count" =
        (n + m * 4) * (n + m * 4) := by
    rw [hrBuild.frame_var "graph.count"
      (by decide)]
    exact hcountυ
  obtain ⟨τ, hrEmit, houtτ⟩ :=
    (emitGraphWord_spec
      (thresholdGraphOfPureCircuit C)
      (by omega) hsizeB hsquareB)
      θ ⟨hsizeθ, hcountθ, hgraphθ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · unfold safeCircuitGraphProgram safeCircuitGraphCost
    exact (hrHeader.seq (hrBuild.seq hrEmit)).mono (by omega)
  · rw [houtτ, houtθ, houtυ]
  · rw [hrEmit.frame_inp (by decide)]
    exact hinθ

end CircuitSafeGraphTailRAM
end FairDivision.FE.Hardness
