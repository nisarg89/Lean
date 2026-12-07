import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeStepRAM
import Mathlib.Tactic

/-!
# Costed dense transpose of the FE source graph

This counted IMP+ pass writes each source edge to its swapped
row-major location. Its postcondition is the exact transposed edge
array used by the incoming-degree scan.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphTransposeLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphTransposeStepRAM

variable {n : ℕ} (G : ThresholdGraph n)

def TransposeInvariant (ρ : Env) : Prop :=
  TransposePrefix G (ρ.arrs "graph.transpose")
    (ρ.vars "graph.i") ∧
  ρ.arrs "graph.edges" = graphEdgeWords G ∧
  ρ.vars "graph.n" = n ∧
  ρ.vars "graph.count" = n * n

/-- Initialize the cursor and transpose all `n²` dense edge words. -/
def transposeGraphEdges : Com :=
  .seq (.assign "graph.i" (.lit 0))
    (.while (.lt (.var "graph.i") (.var "graph.count"))
      transposeStep)

theorem transposeGraphEdges_spec
    (B : ℕ) (hB : n * n + n + 1 < B) :
    Spec B
      (fun σ =>
        (σ.arrs "graph.transpose").length = n * n ∧
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.count" = n * n)
      transposeGraphEdges
      (fun σ τ =>
        τ.arrs "graph.transpose" = transposedEdgeWords G ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.i" = n * n ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (28 * (n * n) + 6) := by
  let I := TransposeInvariant G
  have hNB : n * n < B := by omega
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "graph.i" < n * n)
      transposeStep
      (fun ρ υ => I υ ∧
        υ.vars "graph.i" = ρ.vars "graph.i" + 1)
      24 := by
    intro ρ ⟨⟨hprefix, hsrc, hn, hcount⟩, hlt⟩
    let k : Fin (n * n) := ⟨ρ.vars "graph.i", hlt⟩
    obtain ⟨υ, hr, hp, hiυ, hnυ, hsrcυ, _, _⟩ :=
      transposeStep_run G k B hB ρ rfl hn hsrc hprefix
    have hcountυ : υ.vars "graph.count" = n * n := by
      rw [hr.frame_var "graph.count" (by decide)]
      exact hcount
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨by simpa [k, hiυ] using hp,
        hsrcυ, hnυ, hcountυ⟩
    · simpa [k] using hiυ
  have hle : ∀ ρ, I ρ → ρ.vars "graph.i" ≤ n * n := by
    intro ρ hI
    exact hI.1.2.1
  have hcount : ∀ ρ, I ρ → ρ.vars "graph.count" = n * n :=
    fun _ hI => hI.2.2.2
  have hloop := Spec.forRangeZero
    "graph.i" "graph.count" I (n * n) 24
    hNB hle hcount hstep
  intro σ ⟨hlen, hsrc, hn, hcountσ⟩
  have hpre : I (σ.setVar "graph.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [I, Env.setVar] using
        (TransposePrefix.zero G
          (σ.arrs "graph.transpose") hlen)
    · simpa [I, Env.setVar] using hsrc
    · simpa [I, Env.setVar] using hn
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hpre
  have htranspose : τ.arrs "graph.transpose" =
      transposedEdgeWords G := by
    apply TransposePrefix.finish G
    simpa only [hiτ] using hIτ.1
  refine ⟨τ, ?_, htranspose, hIτ.2.1,
    hIτ.2.2.1, hiτ, ?_, ?_⟩
  · simpa [transposeGraphEdges] using hr
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

end GraphTransposeLoopRAM
end FairDivision.FE.Hardness
