import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeGuardStepRAM
import Mathlib.Tactic

/-!
# Reusable fixed RAM guard for FE threshold graph words

Run this command after unrestricted graph preprocessing has populated
`graph.indegree` and `graph.outdegree`. It scans every vertex, then
normalizes the empty graph to rejection. The result register
`graph.admissible` is exactly one iff the decoded threshold graph
satisfies its public market promise, and exactly zero otherwise. The
command preserves all arrays and both tapes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphAdmissibilityGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeGuardSemantics GraphDegreeGuardStepRAM

private def GuardInvariant {n : ℕ}
    (G : ThresholdGraph n) (ρ : Env) : Prop :=
  ρ.vars "guard.i" ≤ n ∧
  ρ.vars "graph.n" = n ∧
  ρ.arrs "graph.indegree" = graphInDegreeWords G ∧
  ρ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
  ρ.vars "graph.admissible" =
    (if degreePrefixOK G (ρ.vars "guard.i")
      then 1 else 0)

/-- Fixed counted degree scan, before the empty-graph correction. -/
def scanGraphDegrees : Com :=
  .seq (.assign "guard.i" (.lit 0))
    (.while (.lt (.var "guard.i") (.var "graph.n"))
      guardVertexStep)

private theorem scanGraphDegrees_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (hB : n + 1 < B) (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.indegree" = graphInDegreeWords G ∧
        σ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        σ.vars "graph.admissible" = 1)
      scanGraphDegrees
      (fun σ τ =>
        τ.vars "guard.i" = n ∧
        τ.vars "graph.n" = n ∧
        τ.arrs "graph.indegree" = graphInDegreeWords G ∧
        τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
        τ.vars "graph.admissible" =
          (if degreePrefixOK G n then 1 else 0) ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
        τ.out = σ.out)
      (35 * n + 6) := by
  let I := GuardInvariant G
  have hle : ∀ ρ, I ρ → ρ.vars "guard.i" ≤ n :=
    fun _ h => h.1
  have hcount : ∀ ρ, I ρ → ρ.vars "graph.n" = n :=
    fun _ h => h.2.1
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "guard.i" < n)
      guardVertexStep
      (fun ρ υ => I υ ∧
        υ.vars "guard.i" = ρ.vars "guard.i" + 1)
      31 := by
    intro ρ ⟨hI, hlt⟩
    let v : Fin n := ⟨ρ.vars "guard.i", hlt⟩
    obtain ⟨υ, hr, hiυ, hvalidυ,
        harrυ, hinpυ, houtpυ, hframeυ⟩ :=
      guardVertexStep_run G v B hB hB3 ρ
        rfl hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2
    have hlenυ : υ.vars "guard.i" ≤ n := by
      rw [hiυ]
      exact Nat.succ_le_of_lt v.isLt
    have hnυ : υ.vars "graph.n" = n :=
      (hframeυ _ (by decide)).trans hI.2.1
    have hinυ : υ.arrs "graph.indegree" =
        graphInDegreeWords G := by
      rw [harrυ]
      exact hI.2.2.1
    have houtυ : υ.arrs "graph.outdegree" =
        graphOutDegreeWords G := by
      rw [harrυ]
      exact hI.2.2.2.1
    refine ⟨υ, hr, ?_, ?_⟩
    · exact ⟨hlenυ, hnυ, hinυ, houtυ,
        by simpa [hiυ, v] using hvalidυ⟩
    · simpa [v] using hiυ
  have hloop := Spec.forRangeZero
    "guard.i" "graph.n" I n 31
    (by omega : n < B) hle hcount hstep
  intro σ ⟨hn, hin, hout, hvalid⟩
  have hpre : I (σ.setVar "guard.i" 0) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hn
    · simpa [Env.setVar] using hin
    · simpa [Env.setVar] using hout
    · simpa [Env.setVar, degreePrefixOK_zero] using hvalid
  obtain ⟨τ, hr, hIτ, hiτ⟩ := hloop σ hpre
  have harr : τ.arrs = σ.arrs :=
    hr.frame_arrs_eqOn (by decide)
  refine ⟨τ, ?_, hiτ, hIτ.2.1,
    hIτ.2.2.1, hIτ.2.2.2.1,
    ?_, harr, ?_, ?_⟩
  · simpa [scanGraphDegrees, Nat.mul_add,
      Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hr
  · simpa only [hiτ] using hIτ.2.2.2.2
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

/-- The public reusable guard. The scan itself is valid even for a
zero-vertex graph; the final conditional rejects that case. -/
def checkGraphAdmissible : Com :=
  .seq (.assign "graph.admissible" (.lit 1))
    (.seq scanGraphDegrees
      (.ite (.eq (.var "graph.n") (.lit 0))
        (.assign "graph.admissible" (.lit 0))
        .skip))

/-- Exact result and full frame of the fixed graph guard. -/
theorem checkGraphAdmissible_spec {n : ℕ}
    (G : ThresholdGraph n) (B : ℕ)
    (hB : n + 1 < B) (hB3 : 3 < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.arrs "graph.indegree" = graphInDegreeWords G ∧
        σ.arrs "graph.outdegree" = graphOutDegreeWords G)
      checkGraphAdmissible
      (fun σ τ =>
        τ.vars "graph.admissible" =
          (if G.IsAdmissible then 1 else 0) ∧
        τ.vars "graph.n" = n ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (35 * n + 14) := by
  intro σ ⟨hn, hin, hout⟩
  let υ := σ.setVar "graph.admissible" 1
  have hrStart : Run B
      (.assign "graph.admissible" (.lit 1)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign (evalB_lit (by omega : 1 < B) :
        (Expr.lit 1).evalB B σ = some 1))
  obtain ⟨θ, hrScan, hiθ, hnθ, hinθ,
      houtθ, hvalidθ, harrθ, hinpθ, houtpθ⟩ :=
    (scanGraphDegrees_spec G B hB hB3) υ
      ⟨by simpa [υ, Env.setVar] using hn,
       by simpa [υ, Env.setVar] using hin,
       by simpa [υ, Env.setVar] using hout,
       by simp [υ, Env.setVar]⟩
  have hnEval : (Expr.var "graph.n").evalB B θ =
      some n := by
    simpa only [hnθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.n")
        (by simpa only [hnθ] using
          (show n < B by omega)))
  have hzeroEval : (Expr.lit 0).evalB B θ =
      some 0 := evalB_lit (by omega)
  by_cases hzero : n = 0
  · let τ := θ.setVar "graph.admissible" 0
    have hcond : (Cond.eq (.var "graph.n")
        (.lit 0)).evalB B θ = some true := by
      simpa [hzero] using
        (evalB_condEq hnEval hzeroEval)
    have hrClear : Run B
        (.assign "graph.admissible" (.lit 0))
        θ τ 2 := by
      simpa [τ, Expr.size] using
        (Run.assign (evalB_lit (by omega : 0 < B) :
          (Expr.lit 0).evalB B θ = some 0))
    have hrEnd : Run B
        (.ite (.eq (.var "graph.n") (.lit 0))
          (.assign "graph.admissible" (.lit 0))
          .skip) θ τ 6 := by
      simpa [Cond.size, Expr.size] using
        (Run.ite_true (d := (.skip : Com))
          hcond hrClear)
    have hr := hrStart.seq (hrScan.seq hrEnd)
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold checkGraphAdmissible
      exact hr.mono (by omega)
    · have hnot : ¬ G.IsAdmissible := by
        intro h
        exact (Nat.ne_of_gt h.1) hzero
      simp [τ, Env.setVar, hnot]
    · simpa [τ, Env.setVar] using hnθ
    · simpa [τ, Env.setVar] using
        harrθ.trans (by simp [υ, Env.setVar])
    · exact (hrEnd.frame_inp (by decide)).trans
        (hinpθ.trans (hrStart.frame_inp (by decide)))
    · exact (hrEnd.out_eq (by decide)).trans
        (houtpθ.trans (hrStart.out_eq (by decide)))
  · have hcond : (Cond.eq (.var "graph.n")
        (.lit 0)).evalB B θ = some false := by
      simpa [hzero] using
        (evalB_condEq hnEval hzeroEval)
    have hrEnd : Run B
        (.ite (.eq (.var "graph.n") (.lit 0))
          (.assign "graph.admissible" (.lit 0))
          .skip) θ θ 5 := by
      simpa [Cond.size, Expr.size] using
        (Run.ite_false
          (c := (.assign "graph.admissible"
            (.lit 0))) hcond
          (Run.skip (B := B) (σ := θ)))
    have hr := hrStart.seq (hrScan.seq hrEnd)
    refine ⟨θ, ?_, ?_, hnθ, ?_, ?_, ?_⟩
    · unfold checkGraphAdmissible
      exact hr.mono (by omega)
    · have hiff := admissible_iff_degreePrefixOK G
      have hpositive : 0 < n := Nat.pos_of_ne_zero hzero
      have heq : G.IsAdmissible ↔ degreePrefixOK G n := by
        simpa [hpositive] using hiff
      simpa [heq] using hvalidθ
    · exact harrθ.trans (by simp [υ, Env.setVar])
    · exact hinpθ.trans (hrStart.frame_inp (by decide))
    · exact houtpθ.trans (hrStart.out_eq (by decide))

end GraphAdmissibilityGuardRAM
end FairDivision.FE.Hardness
