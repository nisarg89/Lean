import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdOutDegreeLoopRAM

/-!
# FE indegree as an outdegree scan of the transposed dense array

The same fixed costed row-sum program computes incoming degrees when
the source edge matrix is transposed once. The transposition is an
ordinary row-major array permutation; its own costed producer is a
separate phase.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

def ThresholdGraph.transpose {n : ℕ}
    (G : ThresholdGraph n) : ThresholdGraph n :=
  ⟨fun u v => G.edge v u⟩

theorem ThresholdGraph.transpose_outNeighbors {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    (G.transpose.outNeighbors v) = G.inNeighbors v := by
  rfl

theorem ThresholdGraph.transpose_inNeighbors {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n) :
    (G.transpose.inNeighbors v) = G.outNeighbors v := by
  rfl

theorem ThresholdGraph.transpose_transpose {n : ℕ}
    (G : ThresholdGraph n) :
    G.transpose.transpose = G := by
  cases G
  rfl

def transposedEdgeWords {n : ℕ}
    (G : ThresholdGraph n) : List ℕ :=
  graphEdgeWords G.transpose

theorem transposedEdgeWords_length {n : ℕ}
    (G : ThresholdGraph n) :
    (transposedEdgeWords G).length = n * n := by
  simp [transposedEdgeWords, graphEdgeWords_length]

theorem transposedEdgeWords_at {n : ℕ}
    (G : ThresholdGraph n) (u v : Fin n) :
    (transposedEdgeWords G)[(finProdFinEquiv (u, v)).val]'(by
        simpa [transposedEdgeWords_length] using
          (finProdFinEquiv (u, v)).isLt) =
      LiteralBitEmitterRAM.bitWord (G.edge v u) := by
  simpa [transposedEdgeWords, ThresholdGraph.transpose] using
    (graphEdgeWords_at G.transpose u v)

/-- The existing fixed row-scan program computes the indegree from a
represented transposed array, with the same linear instruction bound. -/
theorem scanInDegree_spec {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n) (B : ℕ) (hB : 3 < B)
    (hNB : n * n < B) :
    Lax808846Proofs.Reasoning.Spec B
      (fun σ =>
        σ.arrs "graph.edges" = transposedEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.u" = v.val)
      OutDegreeLoopRAM.scanOutDegree
      (fun σ τ =>
        τ.vars "graph.acc" = (G.inNeighbors v).card ∧
        τ.vars "graph.j" = n ∧
        τ.arrs "graph.edges" = transposedEdgeWords G ∧
        τ.out = σ.out)
      (17 * n + 8) := by
  have hdeg : (G.transpose.outNeighbors v).card ≤ 2 := by
    rw [G.transpose_outNeighbors]
    exact hG.2.1 v
  simpa [transposedEdgeWords, G.transpose_outNeighbors]
    using (OutDegreeLoopRAM.scanOutDegree_spec
      G.transpose v hdeg B hB hNB)

end FairDivision.FE.Hardness
