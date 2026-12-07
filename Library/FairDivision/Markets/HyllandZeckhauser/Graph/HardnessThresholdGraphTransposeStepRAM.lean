import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphTransposeIndexRAM
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# One costed cell of the FE dense graph transpose

The command computes the swapped flat index, loads the original edge
word, writes the transposed cell, and advances its source cursor.  The
completed-prefix invariant is maintained by injectivity of the index
swap.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphTransposeStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphTransposeIndexRAM

/-- One source cell contributes one destination cell. -/
def transposeStep : Com :=
  .seq setTransposeIndex
    (.seq
      (.store "graph.transpose" (.var "graph.dest")
        (.get "graph.edges" (.var "graph.i")))
      (.assign "graph.i"
        (.add (.var "graph.i") (.lit 1))))

/-- The fixed step takes 24 instructions and extends the exact
transposed prefix by one source position. -/
theorem transposeStep_run {n : ℕ}
    (G : ThresholdGraph n) (k : Fin (n * n))
    (B : ℕ) (hB : n * n + n + 1 < B)
    (σ : Env)
    (hi : σ.vars "graph.i" = k.val)
    (hn : σ.vars "graph.n" = n)
    (hsrc : σ.arrs "graph.edges" = graphEdgeWords G)
    (hprefix : TransposePrefix G
      (σ.arrs "graph.transpose") k.val) :
    ∃ τ, Run B transposeStep σ τ 24 ∧
      TransposePrefix G (τ.arrs "graph.transpose")
        (k.val + 1) ∧
      τ.vars "graph.i" = k.val + 1 ∧
      τ.vars "graph.n" = n ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrIndex, hiυ, hnυ, _, _, hdestυ, hinυ,
      houtυ, harrυ⟩ :=
    (setTransposeIndex_spec k B hB) σ ⟨hi, hn⟩
  have hsrcυ : υ.arrs "graph.edges" = graphEdgeWords G := by
    rw [harrυ]
    exact hsrc
  have hprefixυ : TransposePrefix G
      (υ.arrs "graph.transpose") k.val := by
    rw [harrυ]
    exact hprefix
  have hdestB : (swapFlatIndex n k).val < B :=
    (swapFlatIndex n k).isLt.trans (by omega)
  have hdestEval :
      (Expr.var "graph.dest").evalB B υ =
        some (swapFlatIndex n k).val := by
    simpa only [hdestυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.dest") (by simpa only [hdestυ] using hdestB))
  have hsrcB : k.val < B := k.isLt.trans (by omega)
  have hsrcEval :
      (Expr.var "graph.i").evalB B υ = some k.val := by
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.i") (by simpa only [hiυ] using hsrcB))
  let w := (graphEdgeWords G).getD k.val 0
  have hkArr : k.val < (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length] using k.isLt
  have hgetSome :
      (υ.arrs "graph.edges")[k.val]? = some w := by
    rw [hsrcυ]
    rw [List.getElem?_eq_getElem hkArr]
    exact congrArg some (List.getD_eq_getElem _ _ hkArr).symm
  have hwLe : w ≤ 1 := by
    have hword := graphEdgeWords_bound G
      (graphEdgeWords G)[k.val] (List.getElem_mem hkArr)
    exact (List.getD_eq_getElem _ _ hkArr).trans_le hword
  have hwB : w < B := by omega
  have hvalueEval :
      (Expr.get "graph.edges" (.var "graph.i")).evalB B υ =
        some w :=
    evalB_get hsrcEval hgetSome hwB
  have hdestArr : (swapFlatIndex n k).val <
      (υ.arrs "graph.transpose").length := by
    have hlen := hprefixυ.1
    simpa [hlen] using (swapFlatIndex n k).isLt
  let θ := υ.setArr "graph.transpose" (swapFlatIndex n k).val w
  have hrStore : Run B
      (.store "graph.transpose" (.var "graph.dest")
        (.get "graph.edges" (.var "graph.i")))
      υ θ 4 := by
    simpa [θ, Expr.size] using
      (Run.store hdestEval hvalueEval hdestArr)
  have hiθ : θ.vars "graph.i" = k.val := by
    simpa [θ] using hiυ
  have hnextB : k.val + 1 < B := by omega
  have hnextEval :
      (Expr.add (.var "graph.i") (.lit 1)).evalB B θ =
        some (k.val + 1) := by
    have hleft : (Expr.var "graph.i").evalB B θ =
        some k.val := by
      simpa only [hiθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "graph.i") (by simpa only [hiθ] using hsrcB))
    have hright : (Expr.lit 1).evalB B θ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin hleft hright
        (show Bop.add.apply k.val 1 < B from hnextB))
  let τ := θ.setVar "graph.i" (k.val + 1)
  have hrInc : Run B
      (.assign "graph.i"
        (.add (.var "graph.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnextEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [transposeStep, Nat.add_assoc] using
      (hrIndex.seq (hrStore.seq hrInc))
  · have hstep := TransposePrefix.step G
        (υ.arrs "graph.transpose") k hprefixυ
    simpa [τ, θ, Env.setArr, w] using hstep
  · simp [τ, Env.setVar]
  · simpa [τ, θ] using hnυ
  · simpa [τ, θ, Env.setArr, hsrcυ]
  · simpa [τ, θ] using hinυ
  · simpa [τ, θ] using houtυ

end GraphTransposeStepRAM
end FairDivision.FE.Hardness
