import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeCompareRAM
import Mathlib.Tactic

/-!
# One physical vertex step of the FE graph admissibility guard

The step loads an arbitrary graph's two degrees, updates the monotone
validity bit with the three exact inequalities, and advances one
vertex. It does not consume input or write output.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeGuardStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeGuardSemantics GraphDegreeGuardLoadRAM
open GraphDegreeCompareRAM

instance degreePrefixOK_decidable {n : ℕ} (G : ThresholdGraph n) (i : ℕ) :
    Decidable (degreePrefixOK G i) := by
  unfold degreePrefixOK vertexDegreeOK
  infer_instance

/-- One vertex of the fixed graph promise check. -/
def guardVertexStep : Com :=
  .seq loadGuardDegrees
    (.seq compareDegrees
      (.assign "guard.i"
        (.add (.var "guard.i") (.lit 1))))

theorem guardVertexStep_run {n : ℕ}
    (G : ThresholdGraph n) (v : Fin n)
    (B : ℕ) (hB : n + 1 < B) (hB3 : 3 < B)
    (σ : Env)
    (hi : σ.vars "guard.i" = v.val)
    (hIn : σ.arrs "graph.indegree" =
      graphInDegreeWords G)
    (hOut : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hValid : σ.vars "graph.admissible" =
      if degreePrefixOK G v.val then 1 else 0) :
    ∃ τ, Run B guardVertexStep σ τ 31 ∧
      τ.vars "guard.i" = v.val + 1 ∧
      τ.vars "graph.admissible" =
        (if degreePrefixOK G (v.val + 1)
          then 1 else 0) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out ∧
      (∀ x, x ≠ "guard.i" ∧ x ≠ "graph.admissible" ∧
        x ≠ "guard.indeg" ∧ x ≠ "guard.outdeg" →
        τ.vars x = σ.vars x) := by
  have hnB : n < B := by omega
  obtain ⟨υ, hrLoad, hInυ, hOutυ, hiυ,
      harrυ, hinpυ, houtpυ⟩ :=
    loadGuardDegrees_run G v B hnB σ hi hIn hOut
  have hvalidυ : υ.vars "graph.admissible" =
      (if degreePrefixOK G v.val then 1 else 0) := by
    rw [hrLoad.frame_var "graph.admissible" (by decide)]
    exact hValid
  have hInB : (G.inNeighbors v).card < B := by
    have hle : (G.inNeighbors v).card ≤ n := by
      calc
        (G.inNeighbors v).card ≤
            (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  have hOutB : (G.outNeighbors v).card < B := by
    have hle : (G.outNeighbors v).card ≤ n := by
      calc
        (G.outNeighbors v).card ≤
            (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  obtain ⟨θ, hrCompare, hvalidθ, _, _,
      hframeθ, harrθ, hinpθ, houtpθ⟩ :=
    compareDegrees_run B υ
      (G.inNeighbors v).card
      (G.outNeighbors v).card
      hB3 hInB hOutB hInυ hOutυ
  have hiθ : θ.vars "guard.i" = v.val :=
    (hframeθ _ (by decide)).trans hiυ
  have hiB : v.val < B := by omega
  have hnextB : v.val + 1 < B := by omega
  have hleft : (Expr.var "guard.i").evalB B θ =
      some v.val := by
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "guard.i")
        (by simpa only [hiθ] using hiB))
  have hright : (Expr.lit 1).evalB B θ =
      some 1 := evalB_lit (by omega)
  have hsum : (Expr.add (.var "guard.i")
      (.lit 1)).evalB B θ = some (v.val + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright hnextB)
  let τ := θ.setVar "guard.i" (v.val + 1)
  have hrInc : Run B
      (.assign "guard.i"
        (.add (.var "guard.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hsum
  have hvalidNext : τ.vars "graph.admissible" =
      (if degreePrefixOK G (v.val + 1)
        then 1 else 0) := by
    have hstep := degreePrefixOK_succ G v.val v.isLt
    have hlocal : vertexDegreeOK G v ↔
        1 ≤ (G.outNeighbors v).card ∧
        (G.outNeighbors v).card ≤ 2 ∧
        (G.inNeighbors v).card ≤ 2 := by
      simp [vertexDegreeOK, and_comm, and_left_comm,
        and_assoc]
    have hvEta : (⟨v.val, v.isLt⟩ : Fin n) = v :=
      Fin.ext rfl
    have hiff : degreePrefixOK G (v.val + 1) ↔
        degreePrefixOK G v.val ∧
        1 ≤ (G.outNeighbors v).card ∧
        (G.outNeighbors v).card ≤ 2 ∧
        (G.inNeighbors v).card ≤ 2 := by
      simpa only [hvEta, hlocal] using hstep
    rw [hrInc.frame_var "graph.admissible" (by decide),
      hvalidθ, hvalidυ]
    by_cases hp : degreePrefixOK G v.val
    · by_cases hl : 1 ≤ (G.outNeighbors v).card ∧
          (G.outNeighbors v).card ≤ 2 ∧
          (G.inNeighbors v).card ≤ 2
      · have hs : degreePrefixOK G (v.val + 1) :=
          hiff.mpr ⟨hp, hl⟩
        simp only [if_pos hp, if_pos hl, if_pos hs]
      · have hs : ¬ degreePrefixOK G (v.val + 1) := by
          intro hh
          exact hl (hiff.mp hh).2
        simp only [if_neg hl, if_neg hs]
    · have hs : ¬ degreePrefixOK G (v.val + 1) := by
        intro hh
        exact hp (hiff.mp hh).1
      simp only [if_neg hp, if_neg hs, ite_self]
  refine ⟨τ, ?_, ?_, hvalidNext,
    ?_, ?_, ?_, ?_⟩
  · simpa [guardVertexStep, Nat.add_assoc] using
      (hrLoad.seq (hrCompare.seq hrInc))
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using
      harrθ.trans harrυ
  · exact (hrInc.frame_inp (by decide)).trans
      (hinpθ.trans hinpυ)
  · exact (hrInc.out_eq (by decide)).trans
      (houtpθ.trans houtpυ)
  · intro x hx
    rw [hrInc.frame_var x (by simp [Com.wvars, hx.1])]
    rw [hframeθ x hx.2.1]
    rw [hrLoad.frame_var x (by simp [loadGuardDegrees, Com.wvars, hx.2.2.1, hx.2.2.2])]

end GraphDegreeGuardStepRAM
end FairDivision.FE.Hardness
