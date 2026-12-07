import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateTableTotalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateListTableBridge
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTraceNumericEquivalence
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPaddedIndexArray
import Mathlib.Tactic

/-!
# Total gate-table producer in the public circuit representation

The physical loop parses each public gate record and stores its gadget
edge positions. This theorem exposes its successful result through the
same finite gate table used by the manuscript reduction. The sparse
array may retain unused cells above `edge.write`; its used prefix is
exactly the circuit's edge-index list. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateTablePublicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateTableTotalRAM
open CircuitSafeGateTableProgram
open CircuitGateListTableBridge
open CircuitGateTraceNumericEquivalence
open CircuitGateTraceIndices
open CircuitPaddedIndexArray
open LiteralBitEmitterRAM

/-- Every Boolean gate-table suffix either rejects or determines a
public Pure-Circuit with precisely the written sparse graph prefix. -/
theorem safeReadWriteGateTable_public
    (n m B cap : ℕ)
    (source : List Bool)
    (initial : List ℕ)
    (hB : 4 < B)
    (hnB : n < B)
    (hmB : m < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) *
        (n + m * 4) < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hsourceB : source.length + 1 < B)
    (hindexB : 7 * m < B)
    (hinitial : 7 * m ≤ initial.length) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "edge.write" = 0 ∧
        σ.arrs "edge.indices" = initial ∧
        σ.inp = bitWords source ∧
        σ.vars "input.remaining" =
          source.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      safeReadWriteGateTable
      (fun σ τ =>
        τ.vars "gate.g" = m ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ (C : PureCircuit n m)
              (rest : List Bool),
            decodePureGateTable n m source =
              some (C.gate, rest) ∧
            τ.inp = bitWords rest ∧
            τ.vars "edge.write" =
              (thresholdCircuitEdgeIndexList C).length ∧
            (τ.arrs "edge.indices").take
              (τ.vars "edge.write") =
                thresholdCircuitEdgeIndexList C ∧
            τ.vars "input.valid" = 1) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      ((3000 * (source.length + 1) +
          4104) * m + 6) := by
  intro σ hσ
  obtain ⟨τ, hr, hg, hremaining,
      hresult, hbounded, hout⟩ :=
    (safeReadWriteGateTable_total
      n m B cap source
      initial
      hB hnB hmB hNB hgraphSquare
      hcapPos hwidth hsourceB
      hindexB hinitial) σ hσ
  refine ⟨τ, hr, hg, hremaining,
    ?_, hbounded, hout⟩
  rcases hresult with hbad | hgood
  · exact Or.inl hbad
  · rcases hgood with
      ⟨gates, rest, hlen, hparse,
        hin, hcursor, harr, hvalid⟩
    obtain ⟨table, htable, hgates⟩ :=
      decodePureGateList_to_table
        n m source gates rest hparse
    let C : PureCircuit n m := ⟨table⟩
    have htrace :
        gateTraceIndices n m gates =
          thresholdCircuitEdgeIndexList C := by
      rw [hgates]
      exact gateTraceIndices_ofFn_eq_circuit C
    have htraceLen :
        (gateTraceIndices n m gates).length ≤
          7 * m := by
      have h :=
        gateTraceIndices_length_le
          n m gates
      omega
    have hused :
        (τ.arrs "edge.indices").take
          (τ.vars "edge.write") =
            thresholdCircuitEdgeIndexList C := by
      rw [hcursor, harr, htrace]
      exact take_fillIndexSuffix_zero
        initial (thresholdCircuitEdgeIndexList C)
        (by have hlen :
              (thresholdCircuitEdgeIndexList C).length ≤
                7 * m := by
              simpa [← htrace] using htraceLen
            omega)
    exact Or.inr
      ⟨C, rest, by simpa [C] using htable,
        hin, by simpa [htrace] using hcursor,
        hused, hvalid⟩

end CircuitSafeGateTablePublicRAM
end FairDivision.FE.Hardness
