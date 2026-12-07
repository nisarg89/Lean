import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedStoreRAM
import Mathlib.Tactic

/-!
# Exact degree array for any parsed FE graph

The fixed all-row scan computes the full outdegree list on an arbitrary
zero/one adjacency graph. The proof uses the vertex count as the RAM
accumulator bound and preserves input and output tapes for the next
degree guard.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeUnrestrictedAllRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix GraphDegreeUnrestrictedStoreRAM

variable {n : ℕ} (H : ThresholdGraph n)

def DegreeInvariant (ρ : Env) : Prop :=
  PrefixFilled (graphOutDegreeWords H)
    (ρ.arrs "graph.degree") (ρ.vars "graph.u") ∧
  ρ.arrs "graph.edges" = graphEdgeWords H ∧
  ρ.vars "graph.n" = n ∧
  ρ.vars "graph.count" = n

/-- One row scan per vertex. -/
def scanAllDegrees : Com :=
  .seq (.assign "graph.u" (.lit 0))
    (.while (.lt (.var "graph.u") (.var "graph.count"))
      degreeStep)

theorem scanAllDegrees_spec
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B)
    (hnB : n < B) :
    Spec B
      (fun σ =>
        (σ.arrs "graph.degree").length = n ∧
        σ.arrs "graph.edges" = graphEdgeWords H ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.count" = n)
      scanAllDegrees
      (fun σ τ =>
        τ.arrs "graph.degree" = graphOutDegreeWords H ∧
        τ.arrs "graph.edges" = graphEdgeWords H ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.u" = n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((17 * n + 19) * n + 6) := by
  let I := DegreeInvariant H
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "graph.u" < n)
      degreeStep
      (fun ρ υ => I υ ∧
        υ.vars "graph.u" = ρ.vars "graph.u" + 1)
      (17 * n + 15) := by
    intro ρ ⟨⟨hprefix, hsrc, hn, hcount⟩, hlt⟩
    let u : Fin n := ⟨ρ.vars "graph.u", hlt⟩
    obtain ⟨υ, hr, hp, huυ, hnυ, hsrcυ, _, _⟩ :=
      degreeStep_run H u B hB hNB
        ρ rfl hn hsrc hprefix
    have hcountυ : υ.vars "graph.count" = n := by
      rw [hr.frame_var "graph.count" (by decide)]
      exact hcount
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by simpa [u, huυ] using hp,
        hsrcυ, hnυ, hcountυ⟩
    · simpa [u] using huυ
  have hle : ∀ ρ, I ρ → ρ.vars "graph.u" ≤ n := by
    intro ρ hI
    have h := hI.1.2.1
    simpa [graphOutDegreeWords_length] using h
  have hcount : ∀ ρ, I ρ → ρ.vars "graph.count" = n :=
    fun _ hI => hI.2.2.2
  have hloop := Spec.forRangeZero
    "graph.u" "graph.count" I n (17 * n + 15)
    hnB hle hcount hstep
  intro σ ⟨hlen, hsrc, hn, hcountσ⟩
  have hpre : I (σ.setVar "graph.u" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlen' :
          (σ.arrs "graph.degree").length =
            (graphOutDegreeWords H).length := by
        simpa [graphOutDegreeWords_length] using hlen
      simpa [I, Env.setVar] using
        (PrefixFilled.zero (graphOutDegreeWords H)
          (σ.arrs "graph.degree") hlen')
    · simpa [I, Env.setVar] using hsrc
    · simpa [I, Env.setVar] using hn
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hr, hIτ, huτ⟩ := hloop σ hpre
  have hdegree : τ.arrs "graph.degree" =
      graphOutDegreeWords H := by
    apply PrefixFilled.finish
    simpa only [huτ, graphOutDegreeWords_length]
      using hIτ.1
  refine ⟨τ, ?_, hdegree, hIτ.2.1,
    hIτ.2.2.1, huτ, ?_, ?_⟩
  · simpa [scanAllDegrees] using hr
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

end GraphDegreeUnrestrictedAllRAM
end FairDivision.FE.Hardness
