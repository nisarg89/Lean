import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalGraphRAMExecution
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCompleteDimensionGraphCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitDimensionGraphRAMExecution
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitTotalDimensionGraphRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedGraphDimensionsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitPhysicalGraphCost
import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitWordSize
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPublicWordBridge
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRunFinalUnique
import Mathlib.Tactic

/-!
# Promised circuit words take the accepted all-word graph path

The total guarded source program is the same fixed command on every
word. Its separate canonical trace proves that a genuinely encoded,
well-formed circuit is accepted and emits the manuscript threshold
symbol word. Determinism identifies that trace with the all-word run.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitTotalDimensionGraphCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitTotalPhysicalGraphRAM
open CircuitTotalGraphInitial
open CircuitDimensionGraphRAMExecution
open CircuitTotalDimensionGraphRAM
open CircuitCompleteDimensionGraphCanonicalRAM CircuitCompleteDimensionGraphRAM
open CircuitZeroDimensionEmitRAM
open CircuitLengthGuardedGraphDimensionsRAM CircuitLengthGuardedDimensionsCanonicalRAM
open CircuitLengthGuardedGraphTotalRAM
open CircuitPhysicalGraphRAM
open RunFinalUnique
open LiteralBitEmitterRAM

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- A canonical promised source circuit has an accepted run of the
same total public graph program. -/
theorem totalCircuitDimensionGraph_canonical_run
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    let bits := pureCircuitBits C
    let B := totalGraphWordBound bits
    ∃ τ,
      Run B totalCircuitDimensionGraphProgram
        (initEnv
          (totalCircuitGraphExt bits)
          (bits.length :: bitWords bits))
        τ
        ((9 + guardedNatCost n + 2 +
          guardedNatCost m + 2 + 100 + 30) +
          canonicalCompleteDimensionGraphCost n m
            (thresholdCircuitEdgeIndexList C).length +
          100) ∧
      τ.vars "input.valid" = 1 ∧
      τ.vars "circuit.n" = n ∧
      τ.vars "graph.size" = n + m * 4 ∧
      τ.out = n :: (n + m * 4) :: 0 ::
        bitWords
          (thresholdGraphBits
            (thresholdGraphOfPureCircuit C)) := by
  let bits := pureCircuitBits C
  let L := bits.length
  let B := totalGraphWordBound bits
  let σ := initEnv
    (totalCircuitGraphExt bits)
    (bits.length :: bitWords bits)
  have hX : 1 ≤ L + 1 := by omega
  have hB : 10000 * (L + 1) ^ 2 < B := Nat.lt_succ_self _
  have hB16 : 16 * (L + 1) ^ 2 < B := by
    nlinarith [hB]
  have hB4 : 4 < B := by
    nlinarith [hB]
  have hcapB : 4 * (L + 1) < B := by
    nlinarith [hB]
  have hinputB : L < B := by
    nlinarith [hB]
  have hbounded : σ.InpBounded B := by
    intro v hv
    simp only [σ, initEnv,
      List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hinputB
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hv
      cases b <;>
        simp [bitWord] <;> omega
  have hnL : n ≤ 2 * L := by
    simpa [L, bits] using
      canonical_circuit_wire_le_input C hC
  have hmL : m ≤ L := by
    simpa [L, bits] using
      gate_count_le_pureCircuitBits_length C
  have hmBound : m ≤ 2 * L := by omega
  have hsize : n + m * 4 ≤ 6 * L := by
    simpa [L, bits] using
      (canonical_circuit_graph_dimensions C hC).1
  have hindexLength :
      (thresholdCircuitEdgeIndexList C).length ≤
        7 * m :=
    thresholdCircuitEdgeIndexList_length_le C
  have hnB : n < B := by
    nlinarith [hB, hnL]
  have hmB : m < B := by
    nlinarith [hB, hmL]
  have hsizeB : n + m * 4 < B := by
    nlinarith [hB, hsize]
  have hsquareB :
      (n + m * 4) *
        (n + m * 4) < B := by
    have hsquare :=
      Nat.mul_le_mul hsize hsize
    nlinarith [hB]
  have hindexB :
      (thresholdCircuitEdgeIndexList C).length < B := by
    nlinarith [hB, hindexLength, hmL]
  have htableB :
      (bitWords
        (pureGateTableBits n m C.gate)).length < B := by
    have htableLe :
        (pureGateTableBits n m C.gate).length ≤
          bits.length := by
      dsimp [bits, pureCircuitBits]
      simp only [List.length_append]
      omega
    simpa [bitWords] using
      lt_of_le_of_lt htableLe hinputB
  have hDim :
      FairDivision.FE.decodeRationalDimensionsPrefix
        bits =
          some ((n, m),
            pureGateTableBits n m C.gate) := by
    simpa [bits, pureCircuitBits,
      List.append_assoc] using
      FairDivision.FE.decodeRationalDimensionsPrefix_append
        n m (pureGateTableBits n m C.gate)
  have hnCap : n < 16 * (L + 1) := by
    omega
  have hmCap : m < 16 * (L + 1) := by
    omega
  have hzeroBanks :=
    totalCircuitGraph_initEnv bits
  have hindicesσ :
      σ.arrs "edge.indices" =
        List.replicate (7 * m) 0 := by
    rw [show σ.arrs "edge.indices" =
      CircuitTotalPhysicalGraphRAM.initialSparseBank bits from hzeroBanks.1]
    simp [CircuitTotalPhysicalGraphRAM.initialSparseBank, hDim,
      L, hnCap, hmCap]
  have hgraphσ :
      σ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 := by
    rw [show σ.arrs "graph.edges" =
      CircuitTotalPhysicalGraphRAM.initialDenseBank bits from hzeroBanks.2]
    simp [CircuitTotalPhysicalGraphRAM.initialDenseBank, hDim,
      L, hnCap, hmCap]
  have hheaderPre :
      σ.inp =
        (bitWords (pureCircuitBits C)).length ::
          bitWords (pureCircuitBits C) ∧
      σ.InpBounded B := by
    refine ⟨?_, hbounded⟩
    simp [σ, initEnv, bits, bitWords]
  obtain ⟨υ, hrHeader,
      hnυ, hmυ, hsizeυ,
      hgraphCountυ, hinυ,
      hremainingυ, hvalidυ,
      hboundedυ, houtυ⟩ :=
    (readLengthGuardedGraphDimensions_canonical
      C
      (by simpa only [bitWords, List.length_map, L, bits] using hnL)
      (by simpa only [bitWords, List.length_map, L, bits] using hmBound)
      (by simpa only [bitWords, List.length_map, L, bits] using hB16)
      hsizeB hsquareB)
      σ hheaderPre
  have hcapυ :
      υ.vars "input.cap" =
        4 * (L + 1) := by
    obtain ⟨υ', hrTotal,
        hcapυ', _, _, _, _⟩ :=
      (readLengthGuardedGraphDimensions_total
        B bits (by simpa [L] using hB))
        σ ⟨rfl, hbounded⟩
    have heq : υ = υ' :=
      Run.final_unique hrHeader hrTotal
    rw [heq]
    simpa [L] using hcapυ'
  have hindicesυ :
      υ.arrs "edge.indices" =
        List.replicate (7 * m) 0 := by
    rw [hrHeader.frame_arr
      "edge.indices" (by decide)]
    exact hindicesσ
  have hgraphυ :
      υ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 := by
    rw [hrHeader.frame_arr
      "graph.edges" (by decide)]
    exact hgraphσ
  have hpreGraph :
      υ.vars "gate.count" = m ∧
      υ.vars "circuit.n" = n ∧
      υ.vars "graph.size" = n + m * 4 ∧
      υ.vars "graph.count" =
        (n + m * 4) * (n + m * 4) ∧
      υ.arrs "edge.indices" =
        List.replicate (7 * m) 0 ∧
      υ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) *
            (n + m * 4)) 0 ∧
      υ.inp = bitWords
        (pureGateTableBits n m C.gate) ∧
      υ.vars "input.remaining" =
        (bitWords
          (pureGateTableBits n m C.gate)).length ∧
      υ.vars "input.cap" =
        4 * (L + 1) ∧
      υ.vars "input.valid" = 1 ∧
      υ.InpBounded B :=
    ⟨hmυ, hnυ, hsizeυ,
      hgraphCountυ, hindicesυ,
      hgraphυ, hinυ, hremainingυ,
      hcapυ, hvalidυ, hboundedυ⟩
  obtain ⟨θ, hrGraph,
      hvalidθ, _, houtθ⟩ :=
    (completeGateTableDimensionGraphProgram_canonical
      C L (List.replicate (7 * m) 0)
      hB4 hmB hnB hsizeB hsquareB
      hindexB htableB hnL hB16
      hcapB (by simpa using hindexLength))
      υ hpreGraph
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using (show 1 < B by omega)))
        (evalB_lit (by omega : 1 < B)))
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        completeGateTableDimensionGraphProgram
        emitZeroDimensions) υ θ
      (canonicalCompleteDimensionGraphCost n m
        (thresholdCircuitEdgeIndexList C).length +
        100) :=
    (Run.ite_true (d := emitZeroDimensions)
      hcond hrGraph).mono (by simp only [Cond.size, Expr.size]; omega)
  have hr : Run B
      totalCircuitDimensionGraphProgram σ θ
      ((9 + guardedNatCost n + 2 +
        guardedNatCost m + 2 + 100 + 30) +
        canonicalCompleteDimensionGraphCost n m
          (thresholdCircuitEdgeIndexList C).length +
        100) := by
    exact (hrHeader.seq hrBranch).mono (by omega)
  refine ⟨θ, hr, hvalidθ, ?_, ?_, ?_⟩
  · rw [hrGraph.frame_var "circuit.n" (by decide)]
    exact hnυ
  · rw [hrGraph.frame_var "graph.size" (by decide)]
    exact hsizeυ
  · simpa [houtυ, σ, initEnv] using houtθ

/-- Determinism identifies the total all-word run with its genuine
accepted canonical trace on every well-formed source circuit. -/
theorem totalCircuitDimensionGraph_initial_run_canonical_output
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed)
    (τ : Env)
    (hr : Run
      (totalGraphWordBound
        (pureCircuitBits C))
      totalCircuitDimensionGraphProgram
      (initEnv
        (totalCircuitGraphExt
          (pureCircuitBits C))
        ((pureCircuitBits C).length ::
          bitWords (pureCircuitBits C)))
      τ
      (totalGraphRunCost
        (pureCircuitBits C))) :
    τ.out = n :: (n + m * 4) :: 0 ::
      bitWords
        (thresholdGraphBits
          (thresholdGraphOfPureCircuit C)) := by
  obtain ⟨θ, hcanonical,
      _, _, _, houtθ⟩ :=
    totalCircuitDimensionGraph_canonical_run C hC
  have heq : τ = θ :=
    Run.final_unique hr hcanonical
  rw [heq]
  exact houtθ

/-- The selected total-machine output on a promised source has the
exact canonical dimension and graph word. -/
theorem selected_dimension_graph_canonical
    {n m : ℕ} (C : PureCircuit n m)
    (hC : C.WellFormed) :
    totalDimensionGraphOutputWords
      (pureCircuitBits C) =
        n :: (n + m * 4) :: 0 ::
          bitWords
            (thresholdGraphBits
              (thresholdGraphOfPureCircuit C)) := by
  let bits := pureCircuitBits C
  let τ := Classical.choose
    (totalCircuitDimensionGraph_initial_run bits)
  have hr :=
    (Classical.choose_spec
      (totalCircuitDimensionGraph_initial_run bits)).1
  exact totalCircuitDimensionGraph_initial_run_canonical_output
    C hC τ hr

end CircuitTotalDimensionGraphCanonicalRAM
end FairDivision.FE.Hardness
