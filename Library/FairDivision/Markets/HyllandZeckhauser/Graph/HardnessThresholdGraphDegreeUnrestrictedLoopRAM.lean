import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedStepRAM
import Mathlib.Tactic

/-!
# One complete outdegree scan for an arbitrary FE graph

The same fixed counted loop computes a row's full outdegree. Its
accumulator is bounded by the vertex count rather than the degree
two promise, so it runs on every parsed dense zero/one graph word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeUnrestrictedLoopRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

variable {n : ℕ} (G : ThresholdGraph n)
    (u : Fin n)

def OutScanInvariant (ρ : Env) : Prop :=
  ρ.arrs "graph.edges" = graphEdgeWords G ∧
  ρ.vars "graph.n" = n ∧
  ρ.vars "graph.u" = u.val ∧
  ρ.vars "graph.j" ≤ n ∧
  ρ.vars "graph.acc" =
    outDegreePrefix n (graphEdgeWords G) u
      (ρ.vars "graph.j")

def scanOutDegree : Com :=
  .seq (.assign "graph.acc" (.lit 0))
    (.seq (.assign "graph.j" (.lit 0))
      (.while
        (.lt (.var "graph.j") (.var "graph.n"))
        GraphDegreeUnrestrictedStepRAM.outDegreeStep))

theorem scanOutDegree_spec
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.u" = u.val)
      scanOutDegree
      (fun σ τ =>
        τ.vars "graph.acc" = (G.outNeighbors u).card ∧
        τ.vars "graph.j" = n ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.out = σ.out)
      (17 * n + 8) := by
  let I := OutScanInvariant G u
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "graph.j" < n)
      GraphDegreeUnrestrictedStepRAM.outDegreeStep
      (fun ρ τ => I τ ∧
        τ.vars "graph.j" = ρ.vars "graph.j" + 1)
      13 := by
    intro ρ ⟨⟨harr, hn, hu, hle, hacc⟩, hlt⟩
    let j := ρ.vars "graph.j"
    obtain ⟨τ, hr, haccτ, hjτ, hnτ, huτ, harrτ, _⟩ :=
      GraphDegreeUnrestrictedStepRAM.outDegreeStep_run G B
        hB hNB u j hlt ρ harr hn hu rfl hacc
    refine ⟨τ, hr, ?_, ?_⟩
    · refine ⟨harrτ, hnτ, huτ, ?_, ?_⟩
      · rw [hjτ]
        omega
      · simpa only [hjτ] using haccτ
    · simpa [j] using hjτ
  have hle : ∀ ρ, I ρ → ρ.vars "graph.j" ≤ n :=
    fun _ h => h.2.2.2.1
  have hcount : ∀ ρ, I ρ → ρ.vars "graph.n" = n :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "graph.j" "graph.n" I n 13
    (by
      have hleN : n ≤ n * n := n.le_mul_self
      exact hleN.trans_lt hNB)
    hle hcount hstep
  intro σ ⟨harr, hn, hu⟩
  let υ := σ.setVar "graph.acc" 0
  have hrZero : Run B (.assign "graph.acc" (.lit 0))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := σ) (by omega)))
  have hpre : I (υ.setVar "graph.j" 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [υ] using harr
    · simpa [υ, Env.setVar] using hn
    · simpa [υ, Env.setVar] using hu
    · simp [Env.setVar]
    · simp [υ, Env.setVar, outDegreePrefix_zero]
  obtain ⟨τ, hrLoop, hIτ, hjτ⟩ := hloop υ hpre
  have hdegree : τ.vars "graph.acc" =
      (G.outNeighbors u).card := by
    have h := hIτ.2.2.2.2
    rw [hjτ] at h
    rw [outDegreePrefix_full,
      numericOutDegree_graphEdgeWords] at h
    exact h
  refine ⟨τ, ?_, hdegree, hjτ, hIτ.1, ?_⟩
  · simpa only [scanOutDegree] using
      (hrZero.seq hrLoop).mono (K' := 17 * n + 8) (by omega)
  · have hloopOut := hrLoop.out_eq (by decide)
    exact hloopOut.trans (hrZero.out_eq (by decide))

end GraphDegreeUnrestrictedLoopRAM
end FairDivision.FE.Hardness
