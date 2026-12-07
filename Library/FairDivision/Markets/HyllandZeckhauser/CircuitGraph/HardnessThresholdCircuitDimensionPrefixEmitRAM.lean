import FairDivision.Markets.HyllandZeckhauser.CircuitGraph.HardnessThresholdCircuitGraphEmitRAM
import Mathlib.Tactic

/-!
# Prefixing the selected graph word with parsed dimensions

The total Pure-Circuit graph producer already has both dimensions in
registers before serialization. This fixed writer places their two
ordinary natural cells before the existing graph bits. The graph bits
are emitted by the unchanged checked graph writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitDimensionPrefixEmitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitGraphEmitRAM LiteralBitEmitterRAM

/-- The successful graph branch writes exactly two numeric dimensions
and then the usual Boolean graph word. -/
def emitDimensionPrefixGraphWord : Com :=
  .seq (.write (.var "circuit.n"))
    (.seq (.write (.var "graph.size"))
      (.seq (.write (.lit 0)) emitGraphWord))

theorem emitDimensionPrefixGraphWord_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (hB : 2 < B)
    (hnB : n < B)
    (hNB : n + m * 4 < B)
    (hsquareB : (n + m * 4) *
      (n + m * 4) < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.vars "graph.size" = n + m * 4 ∧
        σ.vars "graph.count" =
          (n + m * 4) * (n + m * 4) ∧
        σ.arrs "graph.edges" =
          graphEdgeWords
            (thresholdGraphOfPureCircuit C))
      emitDimensionPrefixGraphWord
      (fun σ τ =>
        τ.out = σ.out ++
          (n :: (n + m * 4) :: 0 ::
            bitWords (thresholdGraphBits
              (thresholdGraphOfPureCircuit C))))
      (6 + (2 + (40 * Nat.size (n + m * 4) + 22) +
        2 + (11 * ((n + m * 4) * (n + m * 4)) + 6))) := by
  intro σ ⟨hn, hsize, hcount, hgraph⟩
  have hnEval : (Expr.var "circuit.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ) (x := "circuit.n")
        (by simpa only [hn] using hnB))
  let υ := { σ with out := σ.out ++ [n] }
  have hwN : Run B (.write (.var "circuit.n"))
      σ υ 2 := by
    simpa [υ, Expr.size] using Run.write hnEval
  have hsizeυ : υ.vars "graph.size" = n + m * 4 :=
    hsize
  have hNEval : (Expr.var "graph.size").evalB B υ =
      some (n + m * 4) := by
    simpa only [hsizeυ] using
      (evalB_var (B := B) (σ := υ) (x := "graph.size")
        (by simpa only [hsizeυ] using hNB))
  let θ := { υ with out := υ.out ++ [n + m * 4] }
  have hwSize : Run B (.write (.var "graph.size"))
      υ θ 2 := by
    simpa [θ, Expr.size] using Run.write hNEval
  let κ := { θ with out := θ.out ++ [0] }
  have hwGuard : Run B (.write (.lit 0)) θ κ 2 := by
    simpa [κ, Expr.size] using
      Run.write (evalB_lit (by omega : 0 < B))
  obtain ⟨τ, hrGraph, houtGraph⟩ :=
    (emitGraphWord_spec
      (thresholdGraphOfPureCircuit C)
      hB hNB hsquareB) κ
      ⟨hsizeυ, hcount, hgraph⟩
  refine ⟨τ, ?_, ?_⟩
  · have hclock : ∀ cost : ℕ, 2 + (2 + (2 + cost)) = 6 + cost := by omega
    rw [← hclock]
    exact hwN.seq (hwSize.seq (hwGuard.seq hrGraph))
  · change τ.out = σ.out ++ n :: (n + m * 4) :: 0 ::
      bitWords (thresholdGraphBits (thresholdGraphOfPureCircuit C))
    rw [houtGraph]
    simp [κ, θ, υ, List.append_assoc]

end CircuitDimensionPrefixEmitRAM
end FairDivision.FE.Hardness
