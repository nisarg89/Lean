import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateLoopRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitIndexArrayFinish
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitEdgeMarkLoopRAM

/-!
# Physical circuit-gadget graph producer after the two dimensions

From canonical gate-table bits, one fixed program writes the sparse
edge-index list and marks the dense zero/one graph array. The output
array is exactly the public threshold graph's row-major edge word.
The two public dimension fields are parsed by the adjoining header
program.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitToGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open CircuitGateLoopRAM CircuitGateIndexArrayFinish
open CircuitEdgeMarkLoopRAM

/-- Fixed gate-table-to-dense-graph command. -/
def buildCircuitGraph : Com :=
  .seq (.assign "edge.write" (.lit 0))
    (.seq readAllGateRecords
      (.seq (.assign "edge.count" (.var "edge.write"))
        markAllEdges))

/-- The program's numeric source input is the canonical gate-table
suffix of a public Pure-Circuit word. -/
theorem buildCircuitGraph_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (tail : List ℕ)
    (hB : 4 < B)
    (hmB : m < B)
    (hNB : n + m * 4 < B)
    (hgraphSquare :
      (n + m * 4) * (n + m * 4) < B)
    (hindexB :
      (thresholdCircuitEdgeIndexList C).length < B)
    (hBinary : ∀ k < n,
      2 ^ (Nat.size k + 1) < B)
    (hSquare : ∀ k < n,
      k * k + k + 1 < B) :
    Spec B
      (fun σ =>
        σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) * (n + m * 4)) 0 ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ++ tail)
      buildCircuitGraph
      (fun σ τ =>
        τ.arrs "graph.edges" =
          graphEdgeWords (thresholdGraphOfPureCircuit C) ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (2 + ((gatePassBudget n + 4) * m + 6) +
        2 + (14 *
          (thresholdCircuitEdgeIndexList C).length + 6)) := by
  intro σ ⟨hgateCount, hn, hsize,
    hindices, hgraph, hinp⟩
  have hzero : (Expr.lit 0).evalB B σ = some 0 :=
    evalB_lit (by omega)
  let υ := σ.setVar "edge.write" 0
  have hrZero : Run B
      (.assign "edge.write" (.lit 0)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hzero)
  have hloopPre :
      υ.vars "gate.count" = m ∧
      υ.vars "circuit.n" = n ∧
      υ.vars "graph.size" = n + m * 4 ∧
      υ.vars "edge.write" = 0 ∧
      υ.arrs "edge.indices" =
        List.replicate
          (thresholdCircuitEdgeIndexList C).length 0 ∧
      υ.inp = bitWords
        (pureGateTableBits n m C.gate) ++ tail := by
    simpa [υ, Env.setVar] using
      (show σ.vars "gate.count" = m ∧
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.arrs "edge.indices" =
          List.replicate
            (thresholdCircuitEdgeIndexList C).length 0 ∧
        σ.inp = bitWords
          (pureGateTableBits n m C.gate) ++ tail from
        ⟨hgateCount, hn, hsize, hindices, hinp⟩)
  obtain ⟨θ, hrLoop, _, hcursorθ,
      hindicesθ, hinθ, houtθ⟩ :=
    (readAllGateRecords_spec C
      (List.replicate
        (thresholdCircuitEdgeIndexList C).length 0)
      tail hB hmB hNB hgraphSquare
      hindexB hBinary hSquare (by simp))
      υ hloopPre
  have hindicesExact : θ.arrs "edge.indices" =
      thresholdCircuitEdgeIndexList C := by
    rw [hindicesθ, fillIndexSuffix_replicate_eq]
  have hgraphθ : θ.arrs "graph.edges" =
      List.replicate
        ((n + m * 4) * (n + m * 4)) 0 := by
    rw [hrLoop.frame_arr "graph.edges" (by decide)]
    simpa [υ] using hgraph
  have hcursorEval :
      (Expr.var "edge.write").evalB B θ =
        some (thresholdCircuitEdgeIndexList C).length := by
    simpa only [hcursorθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "edge.write")
        (by simpa only [hcursorθ] using hindexB))
  let κ := θ.setVar "edge.count"
    (thresholdCircuitEdgeIndexList C).length
  have hrCount : Run B
      (.assign "edge.count" (.var "edge.write"))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      (Run.assign hcursorEval)
  have hmarkerPre :
      κ.vars "edge.count" =
        (thresholdCircuitEdgeIndexList C).length ∧
      κ.arrs "edge.indices" =
        thresholdCircuitEdgeIndexList C ∧
      κ.arrs "graph.edges" =
        List.replicate
          ((n + m * 4) * (n + m * 4)) 0 ∧
      κ.inp = tail := by
    simpa [κ, Env.setVar] using
      (show θ.arrs "edge.indices" =
          thresholdCircuitEdgeIndexList C ∧
        θ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) * (n + m * 4)) 0 ∧
        θ.inp = tail from
        ⟨hindicesExact, hgraphθ, hinθ⟩)
  obtain ⟨τ, hrMark, hgraphτ,
      _, hinτ, houtτ⟩ :=
    (markCircuitGraph_spec C tail
      (by omega) hindexB hNB hgraphSquare)
      κ hmarkerPre
  refine ⟨τ, ?_, hgraphτ, hinτ, ?_⟩
  · let gateClock := (gatePassBudget n + 4) * m + 6
    let markClock := 14 * (thresholdCircuitEdgeIndexList C).length + 6
    change Run B buildCircuitGraph σ τ (2 + gateClock + 2 + markClock)
    rw [Nat.add_assoc (2 + gateClock) 2 markClock, Nat.add_assoc 2 gateClock (2 + markClock)]
    exact hrZero.seq (hrLoop.seq (hrCount.seq hrMark))
  · rw [houtτ, hrCount.out_eq (by decide)]
    exact houtθ.trans (hrZero.out_eq (by decide))

end CircuitToGraphRAM
end FairDivision.FE.Hardness
