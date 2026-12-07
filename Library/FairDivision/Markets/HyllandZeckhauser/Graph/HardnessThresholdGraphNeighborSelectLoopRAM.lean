import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborSelectStepRAM
import Mathlib.Tactic

/-!
# Full costed outgoing-neighbor rank selector

The fixed row scan visits every graph column and returns the unique
neighbor with the requested zero-based rank.  It reads the original
dense edge array and preserves the graph row and rank registers.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NeighborSelectProgram

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

theorem selectOutgoingNeighbor_spec {n : ℕ}
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (u : Fin n) (r : Fin (G.outNeighbors u).card)
    (B : ℕ) (hB : 3 < B)
    (hNB : n * n + n + 1 < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.edges" = graphEdgeWords G ∧
        σ.vars "graph.n" = n ∧
        σ.vars "graph.u" = u.val ∧
        σ.vars "descriptor.rank" = r.val)
      selectOutgoingNeighbor
      (fun σ τ =>
        τ.vars "descriptor.target" =
          (selectedOutgoingNeighbor G u r).val ∧
        τ.arrs "graph.edges" = graphEdgeWords G ∧
        τ.vars "graph.n" = n ∧
        τ.vars "graph.u" = u.val ∧
        τ.vars "descriptor.rank" = r.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (57 * n + 8) := by
  let I := SelectInvariant G u r
  have hle : ∀ ρ, I ρ →
      ρ.vars "graph.j" ≤ n := by
    intro ρ hI
    exact hI.2.2.2.2.2.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "graph.n" = n := by
    intro ρ hI
    exact hI.2.1
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "graph.j" < n)
      selectedNeighborStep
      (fun ρ υ => I υ ∧
        υ.vars "graph.j" = ρ.vars "graph.j" + 1)
      53 := by
    intro ρ ⟨hI, hi⟩
    obtain ⟨υ, hr, hIυ, hiυ, _, _⟩ :=
      selectedNeighborStep_run G hG u r B hB
        hNB ρ hI hi
    exact ⟨υ, hr, hIυ, hiυ⟩
  have hloop := Spec.forRangeZero
    "graph.j" "graph.n" I n 53
    (by omega) hle hcount hstep
  intro σ ⟨hedges, hn, hu, hrank⟩
  let σ₁ := σ.setVar "graph.acc" 0
  have hrAcc : Run B
      (.assign "graph.acc" (.lit 0)) σ σ₁ 2 := by
    simpa [σ₁, Expr.size] using
      (Run.assign
        (evalB_lit (B := B) (σ := σ) (by omega)))
  let σ₂ := σ₁.setVar "graph.j" 0
  have hpre : I σ₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [σ₂, σ₁] using hedges
    · simpa [σ₂, σ₁, Env.setVar] using hn
    · simpa [σ₂, σ₁, Env.setVar] using hu
    · simpa [σ₂, σ₁, Env.setVar] using hrank
    · simp [σ₂, σ₁, Env.setVar,
        outDegreePrefix_zero]
    · simp [σ₂, σ₁, Env.setVar]
    · intro hfalse
      simp [σ₂, σ₁, Env.setVar] at hfalse
  obtain ⟨τ, hrLoop, hIτ, hjτ⟩ :=
    hloop σ₁ hpre
  rcases hIτ with ⟨hedgesτ, hnτ, huτ,
    hrankτ, _, _, htargetτ⟩
  have hfinal : τ.vars "descriptor.target" =
      (selectedOutgoingNeighbor G u r).val :=
    htargetτ (by rw [hjτ]; exact
      (selectedOutgoingNeighbor G u r).isLt)
  refine ⟨τ, ?_, hfinal, hedgesτ,
    hnτ, huτ, hrankτ, ?_, ?_⟩
  · exact (hrAcc.seq hrLoop).mono (by omega)
  · exact (hrLoop.frame_inp (by decide)).trans
      (hrAcc.frame_inp (by decide))
  · exact (hrLoop.out_eq (by decide)).trans
      (hrAcc.out_eq (by decide))

end NeighborSelectProgram
end FairDivision.FE.Hardness
