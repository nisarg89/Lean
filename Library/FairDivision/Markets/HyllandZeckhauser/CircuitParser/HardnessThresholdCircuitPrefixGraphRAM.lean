import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitPaddedEdgeMarkerRAM
import Mathlib.Tactic

/-!
# Graph marking from the exact used prefix

The source gate parser gives a semantic equality for the used prefix
of its capacity-sized index bank. The fixed marker loop consumes only
that prefix, so it can be applied without changing the array shape.
Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitPrefixGraphRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitEdgeMarkLoopRAM
open CircuitPaddedEdgeMarkerRAM

/-- The fixed marker turns any bank whose used prefix is the public
circuit's sparse edge list into the exact dense threshold graph. -/
theorem markCircuitGraph_prefix_spec
    {n m B : ℕ} (C : PureCircuit n m)
    (bank tail : List ℕ)
    (hB : 1 < B)
    (hcountB :
      (thresholdCircuitEdgeIndexList C).length < B)
    (hgraphB :
      (n + m * 4) * (n + m * 4) < B)
    (hprefix :
      bank.take
        (thresholdCircuitEdgeIndexList C).length =
          thresholdCircuitEdgeIndexList C) :
    Spec B
      (fun σ =>
        σ.vars "edge.count" =
          (thresholdCircuitEdgeIndexList C).length ∧
        σ.arrs "edge.indices" = bank ∧
        σ.arrs "graph.edges" =
          List.replicate
            ((n + m * 4) *
              (n + m * 4)) 0 ∧
        σ.inp = tail)
      markAllEdges
      (fun σ τ =>
        τ.arrs "graph.edges" =
          graphEdgeWords
            (thresholdGraphOfPureCircuit C) ∧
        τ.inp = tail ∧
        τ.out = σ.out)
      (14 *
        (thresholdCircuitEdgeIndexList C).length +
          6) := by
  let used :=
    thresholdCircuitEdgeIndexList C
  have hentries : ∀ i,
      (hi : i < used.length) →
        bank[i]? = some used[i] := by
    intro i hi
    have hentry :=
      congrArg (fun xs : List ℕ => xs[i]?)
        (show bank.take used.length = used
          by simpa [used] using hprefix)
    have hbankLength :
        used.length ≤ bank.length := by
      have hlength := congrArg List.length
        (show bank.take used.length = used
          by simpa [used] using hprefix)
      simp at hlength
      omega
    have hiBank : i < bank.length := by
      omega
    simpa [hi, hiBank,
      List.getElem?_eq_getElem
        (l := used) (i := i) hi]
      using hentry
  have hpositions : ∀ p ∈ used,
      p < (n + m * 4) *
        (n + m * 4) := by
    simpa [used] using
      thresholdCircuitEdgeIndexList_bound C
  intro σ hσ
  obtain ⟨τ, hr, hgraph,
      _, hin, hout⟩ :=
    (markAllEdges_padded_spec
      ((n + m * 4) * (n + m * 4))
      B used bank tail hB hcountB
      hgraphB hpositions hentries)
      σ (by simpa [used] using hσ)
  refine ⟨τ, hr, ?_, hin, hout⟩
  rw [hgraph]
  simpa [used] using
    markCircuitEdgeIndices_eq_graphEdgeWords C

end CircuitPrefixGraphRAM
end FairDivision.FE.Hardness
