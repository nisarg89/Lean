import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitGraphEmitRAM

/-!
# Physical Pure-Circuit to threshold-graph producer

This fixed program reads the canonical public Pure-Circuit word, writes
the manuscript's gadget edges into a dense graph array, and emits the
canonical threshold-graph word. Its command does not depend on the
input circuit or on its dimensions. The arrays are allocated in the
machine environment before execution.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPhysicalGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitHeaderRAM CircuitToGraphRAM CircuitGraphEmitRAM CircuitGateLoopRAM

/-- One fixed program for every finite Pure-Circuit. -/
def pureCircuitGraphProgram : Com :=
  .seq readCircuitHeader
    (.seq buildCircuitGraph emitGraphWord)

/-- The cost bound is written separately so it can be transported to
the uniform RAM and Turing-machine layers without expanding it. -/
def pureCircuitGraphCost (n m L : ℕ) : ℕ :=
  (naturalHeaderCost n + 2 +
    naturalHeaderCost m + 2 + 6 + 2 + 4) +
  (2 + ((gatePassBudget n + 4) * m + 6) +
    2 + (14 * L + 6)) +
  (2 + (40 * Nat.size (n + m * 4) + 22) +
    2 + (11 * ((n + m * 4) * (n + m * 4)) + 6))

/-- Exact behavior of the fixed program on every canonical source
word. The bound `B` is the common numeric-word bound for the IMP+
execution; its growth is addressed by the uniform machine theorem. -/
theorem pureCircuitGraphProgram_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (hB : 4 < B)
    (hbinaryN : 2 ^ (Nat.size n + 1) < B)
    (hbinaryM : 2 ^ (Nat.size m + 1) < B)
    (hheaderN : n * n + n + 1 < B)
    (hheaderM : m * m + m + 1 < B)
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
        σ.inp = bitWords (pureCircuitBits C) ∧
        σ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) * (n + m * 4)) 0)
      pureCircuitGraphProgram
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) ∧
        τ.inp = [])
      (pureCircuitGraphCost n m
        (thresholdCircuitEdgeIndexList C).length) := by
  intro σ ⟨hinput, hindices, hgraph⟩
  have hheaderInput :
      σ.inp =
        bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
          bitWords (FairDivision.FE.lengthPrefixedNatBits m) ++
            bitWords (pureGateTableBits n m C.gate) := by
    simpa [pureCircuitBits, bitWords, List.map_append,
      List.append_assoc] using hinput
  obtain ⟨υ, hrHeader, hnυ, hmυ, hsizeυ,
      _, hcountυ, hinυ, houtυ⟩ :=
    (readCircuitHeader_spec n m B
      (bitWords (pureGateTableBits n m C.gate))
      hB hbinaryN hbinaryM hheaderN hheaderM
      hsizeB hsquareB) σ hheaderInput
  have hindicesυ : υ.arrs "edge.indices" =
      List.replicate
        (thresholdCircuitEdgeIndexList C).length 0 := by
    rw [hrHeader.frame_arr "edge.indices" (by decide)]
    exact hindices
  have hgraphυ : υ.arrs "graph.edges" =
      List.replicate
        ((n + m * 4) * (n + m * 4)) 0 := by
    rw [hrHeader.frame_arr "graph.edges" (by decide)]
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
          ((n + m * 4) * (n + m * 4)) 0 ∧
      υ.inp =
        bitWords (pureGateTableBits n m C.gate) ++ [] := by
    simpa using
      (show υ.vars "gate.count" = m ∧
          υ.vars "circuit.n" = n ∧
          υ.vars "graph.size" = n + m * 4 ∧
          υ.arrs "edge.indices" =
            List.replicate
              (thresholdCircuitEdgeIndexList C).length 0 ∧
          υ.arrs "graph.edges" =
            List.replicate
              ((n + m * 4) * (n + m * 4)) 0 ∧
          υ.inp = bitWords (pureGateTableBits n m C.gate) from
        ⟨hmυ, hnυ, hsizeυ, hindicesυ, hgraphυ, hinυ⟩)
  obtain ⟨θ, hrBuild, hgraphθ, hinθ, houtθ⟩ :=
    (buildCircuitGraph_spec C [] hB
      (by omega) hsizeB hsquareB hindexB
      hbinaryWire hsquareWire) υ hbuildPre
  have hsizeθ : θ.vars "graph.size" =
      n + m * 4 := by
    rw [hrBuild.frame_var "graph.size" (by decide)]
    exact hsizeυ
  have hcountθ : θ.vars "graph.count" =
      (n + m * 4) * (n + m * 4) := by
    rw [hrBuild.frame_var "graph.count" (by decide)]
    exact hcountυ
  obtain ⟨τ, hrEmit, houtτ⟩ :=
    (emitGraphWord_spec
      (thresholdGraphOfPureCircuit C)
      (by omega) hsizeB hsquareB) θ
      ⟨hsizeθ, hcountθ, hgraphθ⟩
  refine ⟨τ, ?_, ?_, ?_⟩
  · unfold pureCircuitGraphProgram pureCircuitGraphCost
    exact (hrHeader.seq (hrBuild.seq hrEmit)).mono (by omega)
  · rw [houtτ, houtθ, houtυ]
  · rw [hrEmit.frame_inp (by decide)]
    exact hinθ

end CircuitPhysicalGraphRAM
end FairDivision.FE.Hardness
