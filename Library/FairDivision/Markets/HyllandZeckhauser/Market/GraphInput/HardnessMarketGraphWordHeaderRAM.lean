import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketReadGraphAndEmitRAM
import Mathlib.Tactic

/-!
# Numeric graph-word header for the market RAM reduction

The word-RAM input begins with one natural vertex count followed by
the dense zero/one adjacency words. This fixed two-instruction prefix
loads the vertex and edge counts for the already written graph reader.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphWordHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def readGraphWordHeader : Com :=
  .seq (.read "graph.n")
    (.assign "graph.count"
      (.mul (.var "graph.n") (.var "graph.n")))

theorem readGraphWordHeader_run
    (n B : ℕ)
    (hnB : n < B)
    (hsquareB : n * n < B)
    (rest : List ℕ) (σ : Env)
    (hin : σ.inp = n :: rest) :
    ∃ τ, Run B readGraphWordHeader σ τ 5 ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.count" = n * n ∧
      τ.inp = rest ∧
      τ.arrs = σ.arrs ∧
      τ.out = σ.out := by
  let υ : Env := { σ.setVar "graph.n" n with inp := rest }
  have hrRead : Run B (.read "graph.n") σ υ 1 := by
    simpa [υ] using (Run.read hin)
  have hnυ : υ.vars "graph.n" = n := by
    simp [υ, Env.setVar]
  have hvalue : (Expr.var "graph.n").evalB B υ =
      some n := by
    simpa only [hnυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.n")
        (by simpa only [hnυ] using hnB))
  have hproduct : (Expr.mul (.var "graph.n")
      (.var "graph.n")).evalB B υ =
        some (n * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hvalue hvalue hsquareB)
  let τ := υ.setVar "graph.count" (n * n)
  have hrCount : Run B
      (.assign "graph.count"
        (.mul (.var "graph.n") (.var "graph.n")))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hproduct)
  refine ⟨τ, by simpa [readGraphWordHeader]
    using hrRead.seq hrCount,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simp [τ, υ, Env.setVar]
  · simp [τ, υ, Env.setVar]
  · simp [τ, υ, Env.setVar]

end GraphWordHeaderRAM
end FairDivision.FE.Hardness
