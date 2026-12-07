import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGraphDimensionsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitGraphEmitRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitToGraphRAM
import Mathlib.Tactic

/-!
# Safe-header physical Pure-Circuit gadget producer

The fixed program begins with safe physical length and dimension reads.
On canonical inputs its gate pass and dense graph emitter agree exactly
with the public threshold-gadget word. This command is the canonical
branch of the total guarded producer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafePhysicalGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitSafeGraphDimensionsRAM CircuitSafeDimensionsRAM
open CircuitToGraphRAM CircuitGraphEmitRAM CircuitGateLoopRAM

def safeCircuitGraphProgram : Com :=
  .seq readSafeGraphDimensions
    (.seq buildCircuitGraph emitGraphWord)

def safeCircuitGraphCost (n m E : ℕ) : ℕ :=
  (3 + safeNatCost n + 2 +
    safeNatCost m + 2 + 6 + 4) +
  (2 + ((gatePassBudget n + 4) * m + 6) +
    2 + (14 * E + 6)) +
  (2 + (40 * Nat.size (n + m * 4) + 22) +
    2 + (11 * ((n + m * 4) *
      (n + m * 4)) + 6))

theorem safeCircuitGraphProgram_canonical
    {n m B : ℕ} (C : PureCircuit n m)
    (hB : 4 < B)
    (hbinN : 2 ^ (Nat.size n + 1) < B)
    (hbinM : 2 ^ (Nat.size m + 1) < B)
    (hinputB :
      (bitWords (pureCircuitBits C)).length < B)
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
          (bitWords (pureCircuitBits C)).length ::
            bitWords (pureCircuitBits C) ∧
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
        τ.inp = [])
      (safeCircuitGraphCost n m
        (thresholdCircuitEdgeIndexList C).length) := by
  intro σ ⟨hin, hindices, hgraph, hbounded⟩
  obtain ⟨υ, hrHeader, hnυ, hmυ,
    hsizeυ, hcountυ, hinυ,
    hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeGraphDimensions_canonical C
      hB hbinN hbinM hinputB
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
          (pureGateTableBits n m C.gate) ++ [] := by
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
            (pureGateTableBits n m C.gate) from
        ⟨hmυ, hnυ, hsizeυ,
          hindicesυ, hgraphυ, hinυ⟩)
  obtain ⟨θ, hrBuild, hgraphθ,
    hinθ, houtθ⟩ :=
    (buildCircuitGraph_spec C []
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

end CircuitSafePhysicalGraphRAM
end FairDivision.FE.Hardness
