import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitToGraphRAM
import Algorithms.Complexity.WordPrograms.HardnessNatHeaderWriterRAM
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# Fixed public threshold graph word emitter

The dense numeric edge array is serialized by the existing generic
word-array writer, preceded by the existing self-delimiting natural
header writer. This is the exact Boolean threshold graph word under
the fixed zero/one numeric-bit representation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitGraphEmitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM NatHeaderWriterRAM

/-- Emit the registered graph size and all row-major edge bits. -/
def emitGraphWord : Com :=
  .seq (.assign "hdr.v" (.var "graph.size"))
    (.seq emitNatHeader
      (.seq (.assign "output.count" (.var "graph.count"))
        (FairDivision.FE.sparseWriteWordPrefix
          "graph.edges")))

/-- The fixed emitter appends precisely the public graph word. -/
theorem emitGraphWord_spec
    {N B : ℕ} (G : ThresholdGraph N)
    (hB : 2 < B)
    (hNB : N < B)
    (hsquareB : N * N < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.size" = N ∧
        σ.vars "graph.count" = N * N ∧
        σ.arrs "graph.edges" = graphEdgeWords G)
      emitGraphWord
      (fun σ τ =>
        τ.out = σ.out ++
          bitWords (thresholdGraphBits G))
      (2 + (40 * Nat.size N + 22) +
        2 + (11 * (N * N) + 6)) := by
  intro σ ⟨hsize, hcount, harray⟩
  have hsizeEval :
      (Expr.var "graph.size").evalB B σ = some N := by
    simpa only [hsize] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.size")
        (by simpa only [hsize] using hNB))
  let υ := σ.setVar "hdr.v" N
  have hrHeaderVar : Run B
      (.assign "hdr.v" (.var "graph.size"))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hsizeEval)
  obtain ⟨θ, hrHeader, houtHeader⟩ :=
    (emitNatHeader_spec B N hB hNB) υ
      (by simp [υ, Env.setVar])
  have hcountθ : θ.vars "graph.count" = N * N := by
    rw [hrHeader.frame_var "graph.count" (by decide),
      show υ.vars "graph.count" =
        σ.vars "graph.count" by simp [υ, Env.setVar]]
    exact hcount
  have hcountEval :
      (Expr.var "graph.count").evalB B θ =
        some (N * N) := by
    simpa only [hcountθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.count")
        (by simpa only [hcountθ] using hsquareB))
  let κ := θ.setVar "output.count" (N * N)
  have hrCount : Run B
      (.assign "output.count" (.var "graph.count"))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      (Run.assign hcountEval)
  have harrayκ : κ.arrs "graph.edges" =
      graphEdgeWords G := by
    rw [show κ.arrs "graph.edges" =
        θ.arrs "graph.edges" by simp [κ, Env.setVar],
      hrHeader.frame_arr "graph.edges" (by decide)]
    simpa [υ] using harray
  have hwords : ∀ w ∈ graphEdgeWords G, w < B := by
    intro w hw
    have hsmall := graphEdgeWords_bound G w hw
    omega
  obtain ⟨τ, hrEdges, houtEdges,
      _, _⟩ :=
    (FairDivision.FE.sparseWriteWordPrefix_spec
      B (N * N) "graph.edges"
      (graphEdgeWords G) hsquareB
      (by simp [graphEdgeWords_length])
      hwords) κ
      ⟨harrayκ, by simp [κ, Env.setVar]⟩
  refine ⟨τ, ?_, ?_⟩
  · let headerClock := 40 * Nat.size N + 22
    let edgeClock := 11 * (N * N) + 6
    change Run B emitGraphWord σ τ (2 + headerClock + 2 + edgeClock)
    rw [Nat.add_assoc (2 + headerClock) 2 edgeClock,
      Nat.add_assoc 2 headerClock (2 + edgeClock)]
    exact hrHeaderVar.seq (hrHeader.seq (hrCount.seq hrEdges))
  · change τ.out = σ.out ++ bitWords (thresholdGraphBits G)
    rw [houtEdges]
    have htake :
        (graphEdgeWords G).take (N * N) =
          graphEdgeWords G := by
      simp [graphEdgeWords_length]
    rw [htake]
    rw [hrCount.out_eq (by decide), houtHeader]
    have houtυ : υ.out = σ.out := rfl
    rw [houtυ]
    rw [graphInputWord_eq_header_append_edges G, List.append_assoc]

end CircuitGraphEmitRAM
end FairDivision.FE.Hardness
