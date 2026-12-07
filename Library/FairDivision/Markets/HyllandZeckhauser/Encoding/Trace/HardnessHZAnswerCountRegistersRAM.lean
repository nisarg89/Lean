import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSizeFromPrefixRAM
import Mathlib.Tactic

/-!
# Fixed transfer from graph and market dimensions to HZ-answer registers

The graph-word preprocessor computes `graph.n` and `market.size` from the
public graph. This constant-size command copies them into the runtime
counts used by the fixed answer parser and output writer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerCountRegistersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Four assignments; no graph dimension is embedded in source code. -/
def initializeHZAnswerCounts : Com :=
  .seq (.assign "hz.price.count"
    (.var "market.size"))
    (.seq (.assign "hz.base.count"
      (.var "graph.n"))
      (.seq (.assign "answer.count"
        (.var "graph.n"))
        (.assign "hz.alloc.count"
          (.mul (.var "market.size")
            (.var "market.size")))))

/-- Exact counts and no input/output change. -/
theorem initializeHZAnswerCounts_spec
    (B n A : ℕ)
    (hnB : n < B) (hAB : A < B)
    («hA²B» : A * A < B) :
    Spec B
      (fun σ =>
        σ.vars "graph.n" = n ∧
        σ.vars "market.size" = A)
      initializeHZAnswerCounts
      (fun σ τ =>
        τ.vars "hz.price.count" = A ∧
        τ.vars "hz.base.count" = n ∧
        τ.vars "answer.count" = n ∧
        τ.vars "hz.alloc.count" = A * A ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out ∧
        τ.arrs = σ.arrs)
      10 := by
  have evalReg (σ : Env) (name : String) (value : ℕ)
      (hEq : σ.vars name = value) (hValue : value < B) :
      (Expr.var name).evalB B σ = some value := by
    have hBound : σ.vars name < B := by rw [hEq]; exact hValue
    simpa only [hEq] using (evalB_var (B := B) (σ := σ) (x := name) hBound)
  intro σ ⟨hn, hA⟩
  have hgraphEval :
      (Expr.var "graph.n").evalB B σ = some n :=
    evalReg σ "graph.n" n hn hnB
  have hmarketEval :
      (Expr.var "market.size").evalB B σ = some A :=
    evalReg σ "market.size" A hA hAB
  let υ := σ.setVar "hz.price.count" A
  have hrPrice : Run B
      (.assign "hz.price.count" (.var "market.size"))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.assign hmarketEval)
  have hgraphυ : υ.vars "graph.n" = n := by
    rw [hrPrice.frame_var "graph.n" (by decide)]
    exact hn
  have hmarketυ : υ.vars "market.size" = A := by
    rw [hrPrice.frame_var "market.size" (by decide)]
    exact hA
  let θ := υ.setVar "hz.base.count" n
  have hrBase : Run B
      (.assign "hz.base.count" (.var "graph.n"))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      (Run.assign
        (evalReg υ "graph.n" n hgraphυ hnB))
  have hgraphθ : θ.vars "graph.n" = n := by
    rw [hrBase.frame_var "graph.n" (by decide)]
    exact hgraphυ
  have hmarketθ : θ.vars "market.size" = A := by
    rw [hrBase.frame_var "market.size" (by decide)]
    exact hmarketυ
  let ρ := θ.setVar "answer.count" n
  have hrAnswer : Run B
      (.assign "answer.count" (.var "graph.n"))
      θ ρ 2 := by
    simpa [ρ, Expr.size] using
      (Run.assign
        (evalReg θ "graph.n" n hgraphθ hnB))
  have hmarketρ : ρ.vars "market.size" = A := by
    rw [hrAnswer.frame_var "market.size" (by decide)]
    exact hmarketθ
  have hproduct :
      (Expr.mul (.var "market.size")
        (.var "market.size")).evalB B ρ =
        some (A * A) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalReg ρ "market.size" A hmarketρ hAB)
        (evalReg ρ "market.size" A hmarketρ hAB)
        «hA²B»)
  let τ := ρ.setVar "hz.alloc.count" (A * A)
  have hrAlloc : Run B
      (.assign "hz.alloc.count"
        (.mul (.var "market.size")
          (.var "market.size")))
      ρ τ 4 := by
    simpa [τ, Expr.size] using
      (Run.assign hproduct)
  have hrun : Run B initializeHZAnswerCounts
      σ τ 10 := by
    simpa [initializeHZAnswerCounts,
      Nat.add_assoc] using
      hrPrice.seq (hrBase.seq
        (hrAnswer.seq hrAlloc))
  refine ⟨τ, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrAlloc.frame_var "hz.price.count"
      (by decide),
      hrAnswer.frame_var "hz.price.count"
        (by decide),
      hrBase.frame_var "hz.price.count"
        (by decide)]
    simp [υ]
  · rw [hrAlloc.frame_var "hz.base.count"
      (by decide),
      hrAnswer.frame_var "hz.base.count"
        (by decide)]
    simp [θ]
  · rw [hrAlloc.frame_var "answer.count"
      (by decide)]
    simp [ρ]
  · simp [τ]
  · exact hrun.frame_inp (by decide)
  · exact hrun.out_eq (by decide)
  · exact hrun.frame_arrs_eqOn (by decide)

end HZAnswerCountRegistersRAM
end FairDivision.FE.Hardness
