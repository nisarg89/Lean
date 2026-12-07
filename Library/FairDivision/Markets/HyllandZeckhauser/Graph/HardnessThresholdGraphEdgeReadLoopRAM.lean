import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphEdgeReadStepRAM

/-!
# Costed row-major source-graph edge reader

Once the framed vertex count is known, this IMP+ loop consumes exactly
`n²` edge words. It fills a preallocated array with the canonical dense
edge representation and leaves the following input suffix untouched.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphEdgeReadLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (G : ThresholdGraph n) (tail : List ℕ)

/-- Current array prefix and unread edge suffix. -/
def EdgeReadInvariant (ρ : Env) : Prop :=
  PrefixFilled (graphEdgeWords G)
    (ρ.arrs "graph.edges") (ρ.vars "graph.i") ∧
  ρ.vars "graph.count" = n * n ∧
  ρ.inp = (graphEdgeWords G).drop (ρ.vars "graph.i") ++ tail

def readGraphEdges : Com :=
  .seq (.assign "graph.i" (.lit 0))
    (.while (.lt (.var "graph.i") (.var "graph.count"))
      GraphEdgeReadStepRAM.readEdgeStep)

theorem readGraphEdges_spec
    (B : ℕ) (hB : 1 < B) (hNB : n * n < B) :
    Spec B
      (fun σ =>
        (σ.arrs "graph.edges").length = n * n ∧
        σ.vars "graph.count" = n * n ∧
        σ.inp = graphEdgeWords G ++ tail)
      readGraphEdges
      (fun σ τ =>
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.inp = tail ∧
        τ.out = σ.out)
      (12 * (n * n) + 6) := by
  let target := graphEdgeWords G
  let I := EdgeReadInvariant G tail
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "graph.i" < n * n)
      GraphEdgeReadStepRAM.readEdgeStep
      (fun ρ υ => I υ ∧
        υ.vars "graph.i" = ρ.vars "graph.i" + 1)
      8 := by
    intro ρ ⟨⟨hprefix, hcount, hinp⟩, hlt⟩
    let i := ρ.vars "graph.i"
    have hi : i < target.length := by
      simpa [target, graphEdgeWords_length] using hlt
    have hiArr : i < (ρ.arrs "graph.edges").length := by
      simpa [hprefix.1] using hi
    have hiNextB : i + 1 < B := by omega
    have hwB : target[i] < B := by
      have hbound := graphEdgeWords_bound G
        target[i] (List.getElem_mem hi)
      omega
    have hin : ρ.inp =
        target[i] :: (target.drop (i + 1) ++ tail) := by
      rw [hinp]
      simpa only [target, i, List.cons_append] using
        (congrArg (fun l : List ℕ => l ++ tail)
          (List.cons_getElem_drop_succ (l := target) (n := i)
            (h := hi))).symm
    obtain ⟨υ, hr, harray, hiυ, hinυ, _⟩ :=
      GraphEdgeReadStepRAM.readEdgeStep_run B i
        target[i] (target.drop (i + 1) ++ tail)
        ρ hB hiNextB hwB rfl hiArr hin
    have hprefixυ : PrefixFilled target
        (υ.arrs "graph.edges") (i + 1) := by
      rw [harray]
      exact PrefixFilled.step target
        (ρ.arrs "graph.edges") i hprefix hi
    have hcountυ : υ.vars "graph.count" = n * n := by
      rw [hr.frame_var "graph.count" (by decide)]
      exact hcount
    refine ⟨υ, hr, ?_, ?_⟩
    · refine ⟨?_, hcountυ, ?_⟩
      · simpa only [hiυ] using hprefixυ
      · simpa only [hiυ] using hinυ
    · simpa [i] using hiυ
  have hle : ∀ ρ, I ρ → ρ.vars "graph.i" ≤ n * n := by
    intro ρ hI
    simpa [I, target, graphEdgeWords_length] using hI.1.2.1
  have hcount : ∀ ρ, I ρ → ρ.vars "graph.count" = n * n :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "graph.i" "graph.count" I (n * n) 8
    hNB hle hcount hstep
  intro σ ⟨hlen, hcountσ, hinpσ⟩
  have hpre : I (σ.setVar "graph.i" 0) := by
    refine ⟨?_, ?_, ?_⟩
    · have hlen' :
          (σ.arrs "graph.edges").length = target.length := by
        simpa [target, graphEdgeWords_length] using hlen
      simpa [I, target] using
        (PrefixFilled.zero target
          (σ.arrs "graph.edges") hlen')
    · simpa [I, Env.setVar] using hcountσ
    · simpa [I, target, Env.setVar] using hinpσ
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have harray : τ.arrs "graph.edges" = target := by
    apply PrefixFilled.finish
    simpa only [hidxτ, target, graphEdgeWords_length]
      using hIτ.1
  have hinp : τ.inp = tail := by
    have h := hIτ.2.2
    have hdrop : (graphEdgeWords G).drop (n * n) = [] := by
      simpa only [graphEdgeWords_length] using
        (List.drop_length (l := graphEdgeWords G))
    simpa only [hidxτ, hdrop, List.nil_append] using h
  refine ⟨τ, ?_, harray, hinp, ?_⟩
  · simpa [readGraphEdges] using hr
  · exact hr.out_eq (by decide)

end GraphEdgeReadLoopRAM
end FairDivision.FE.Hardness
