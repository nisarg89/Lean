import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeRejectRAM
import Mathlib.Tactic

/-!
# Three fixed comparisons for a graph vertex

After the unrestricted pair loader, a vertex passes precisely when
outdegree is one or two and indegree is at most two. Each failed test
clears a monotone validity flag.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeCompareRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphDegreeRejectRAM

/-- One fixed three-comparison flag update. -/
def compareDegrees : Com :=
  .seq (rejectOn (.lt (.var "guard.outdeg") (.lit 1)))
    (.seq (rejectOn (.lt (.lit 2) (.var "guard.outdeg")))
      (rejectOn (.lt (.lit 2) (.var "guard.indeg"))))

theorem compareDegrees_run
    (B : ℕ) (σ : Env) (dIn dOut : ℕ)
    (hB : 3 < B) (hinB : dIn < B)
    (houtB : dOut < B)
    (hin : σ.vars "guard.indeg" = dIn)
    (hout : σ.vars "guard.outdeg" = dOut) :
    ∃ τ, Run B compareDegrees σ τ 21 ∧
      τ.vars "graph.admissible" =
        (if 1 ≤ dOut ∧ dOut ≤ 2 ∧ dIn ≤ 2
          then σ.vars "graph.admissible" else 0) ∧
      τ.vars "guard.indeg" = dIn ∧
      τ.vars "guard.outdeg" = dOut ∧
      (∀ x, x ≠ "graph.admissible" → τ.vars x = σ.vars x) ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  let b₁ : Bool := decide (dOut < 1)
  let b₂ : Bool := decide (2 < dOut)
  let b₃ : Bool := decide (2 < dIn)
  have hc₁ : (Cond.lt (.var "guard.outdeg")
      (.lit 1)).evalB B σ = some b₁ := by
    simpa [b₁, hout] using
      (evalB_condLt
        (evalB_var (B := B) (σ := σ)
          (x := "guard.outdeg")
          (by simpa [hout] using houtB))
        (evalB_lit (by omega : 1 < B)))
  obtain ⟨υ, hr₁, hvalidυ, hframeυ,
      harrυ, hinpυ, houtpυ⟩ :=
    rejectOn_run B σ _ b₁ (by omega) hc₁
  have hInυ : υ.vars "guard.indeg" = dIn :=
    (hframeυ _ (by decide)).trans hin
  have hOutυ : υ.vars "guard.outdeg" = dOut :=
    (hframeυ _ (by decide)).trans hout
  have hc₂ : (Cond.lt (.lit 2)
      (.var "guard.outdeg")).evalB B υ = some b₂ := by
    simpa [b₂, hOutυ] using
      (evalB_condLt
        (evalB_lit (by omega : 2 < B))
        (evalB_var (B := B) (σ := υ)
          (x := "guard.outdeg")
          (by simpa [hOutυ] using houtB)))
  obtain ⟨θ, hr₂, hvalidθ, hframeθ,
      harrθ, hinpθ, houtpθ⟩ :=
    rejectOn_run B υ _ b₂ (by omega) hc₂
  have hInθ : θ.vars "guard.indeg" = dIn :=
    (hframeθ _ (by decide)).trans hInυ
  have hc₃ : (Cond.lt (.lit 2)
      (.var "guard.indeg")).evalB B θ = some b₃ := by
    simpa [b₃, hInθ] using
      (evalB_condLt
        (evalB_lit (by omega : 2 < B))
        (evalB_var (B := B) (σ := θ)
          (x := "guard.indeg")
          (by simpa [hInθ] using hinB)))
  obtain ⟨τ, hr₃, hvalidτ, hframeτ,
      harrτ, hinpτ, houtpτ⟩ :=
    rejectOn_run B θ _ b₃ (by omega) hc₃
  have hOutθ : θ.vars "guard.outdeg" = dOut :=
    (hframeθ _ (by decide)).trans hOutυ
  have hInτ : τ.vars "guard.indeg" = dIn :=
    (hframeτ _ (by decide)).trans hInθ
  have hOutτ : τ.vars "guard.outdeg" = dOut :=
    (hframeτ _ (by decide)).trans hOutθ
  have hframe : ∀ x, x ≠ "graph.admissible" →
      τ.vars x = σ.vars x := by
    intro x hx
    exact (hframeτ x hx).trans
      ((hframeθ x hx).trans (hframeυ x hx))
  have hvalid : τ.vars "graph.admissible" =
      (if 1 ≤ dOut ∧ dOut ≤ 2 ∧ dIn ≤ 2
        then σ.vars "graph.admissible" else 0) := by
    rw [hvalidτ, hvalidθ, hvalidυ]
    by_cases h₁ : dOut < 1
    · have hbad : ¬ (1 ≤ dOut ∧ dOut ≤ 2 ∧ dIn ≤ 2) := by omega
      simp [b₁, h₁, hbad]
    · by_cases h₂ : 2 < dOut
      · have hbad : ¬ (1 ≤ dOut ∧ dOut ≤ 2 ∧ dIn ≤ 2) := by omega
        simp [b₁, b₂, h₁, h₂, hbad]
      · by_cases h₃ : 2 < dIn
        · have hbad : ¬ (1 ≤ dOut ∧ dOut ≤ 2 ∧ dIn ≤ 2) := by omega
          simp [b₁, b₂, b₃, h₁, h₂, h₃, hbad]
        · have hgood : 1 ≤ dOut ∧ dOut ≤ 2 ∧
              dIn ≤ 2 := by omega
          simp [b₁, b₂, b₃, h₁, h₂, h₃,
            hgood]
  refine ⟨τ, ?_, hvalid, hInτ, hOutτ,
    hframe, ?_, ?_, ?_⟩
  · simpa [compareDegrees, rejectOn, Cond.size,
      Expr.size, Nat.add_assoc] using
      (hr₁.seq (hr₂.seq hr₃))
  · exact harrτ.trans (harrθ.trans harrυ)
  · exact hinpτ.trans (hinpθ.trans hinpυ)
  · exact houtpτ.trans (houtpθ.trans houtpυ)

end GraphDegreeCompareRAM
end FairDivision.FE.Hardness
