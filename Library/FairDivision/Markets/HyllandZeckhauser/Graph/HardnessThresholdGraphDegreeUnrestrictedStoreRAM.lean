import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeArray
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphDegreeUnrestrictedLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefixCore
import Mathlib.Tactic

/-!
# Store one arbitrary FE graph outdegree

The fixed row scan is followed by the existing indexed store and row
cursor increment. The stored count is at most the number of vertices,
so the graph-square word bound suffices without any degree promise.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeUnrestrictedStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix GraphDegreeUnrestrictedLoopRAM

/-- One complete degree row, one store, and a cursor increment. -/
def degreeStep : Com :=
  .seq scanOutDegree
    (.seq
      (.store "graph.degree" (.var "graph.u")
        (.var "graph.acc"))
      (.assign "graph.u"
        (.add (.var "graph.u") (.lit 1))))

theorem degreeStep_run {n : ℕ}
    (H : ThresholdGraph n) (u : Fin n)
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B)
    (σ : Env)
    (hu : σ.vars "graph.u" = u.val)
    (hn : σ.vars "graph.n" = n)
    (hsrc : σ.arrs "graph.edges" = graphEdgeWords H)
    (hprefix : PrefixFilled (graphOutDegreeWords H)
      (σ.arrs "graph.degree") u.val) :
    ∃ τ, Run B degreeStep σ τ (17 * n + 15) ∧
      PrefixFilled (graphOutDegreeWords H)
        (τ.arrs "graph.degree") (u.val + 1) ∧
      τ.vars "graph.u" = u.val + 1 ∧
      τ.vars "graph.n" = n ∧
      τ.arrs "graph.edges" = graphEdgeWords H ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨υ, hrScan, hacc, _, hsrcυ, houtυ⟩ :=
    (scanOutDegree_spec H u B hB hNB)
      σ ⟨hsrc, hn, hu⟩
  have huυ : υ.vars "graph.u" = u.val := by
    rw [hrScan.frame_var "graph.u" (by decide)]
    exact hu
  have hnυ : υ.vars "graph.n" = n := by
    rw [hrScan.frame_var "graph.n" (by decide)]
    exact hn
  have hprefixυ : PrefixFilled (graphOutDegreeWords H)
      (υ.arrs "graph.degree") u.val := by
    rw [hrScan.frame_arr "graph.degree" (by decide)]
    exact hprefix
  have huB : u.val < B := by
    have hnB : n < B :=
      (n.le_mul_self).trans_lt hNB
    exact u.isLt.trans hnB
  have hidxEval :
      (Expr.var "graph.u").evalB B υ = some u.val := by
    simpa only [huυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.u") (by simpa only [huυ] using huB))
  have haccB : (H.outNeighbors u).card < B := by
    have hdegreeBound :
        (H.outNeighbors u).card ≤ n := by
      calc
        (H.outNeighbors u).card ≤
            (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hnB : n < B :=
      (n.le_mul_self).trans_lt hNB
    omega
  have hvalEval :
      (Expr.var "graph.acc").evalB B υ =
        some (H.outNeighbors u).card := by
    simpa only [hacc] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.acc") (by simpa only [hacc] using haccB))
  have huArr : u.val < (υ.arrs "graph.degree").length := by
    have hlen := hprefixυ.1
    simpa [hlen, graphOutDegreeWords_length] using u.isLt
  let θ := υ.setArr "graph.degree" u.val
    (H.outNeighbors u).card
  have hrStore : Run B
      (.store "graph.degree" (.var "graph.u")
        (.var "graph.acc")) υ θ 3 := by
    simpa [θ, Expr.size] using
      (Run.store hidxEval hvalEval huArr)
  have htarget :
      (graphOutDegreeWords H)[u.val]'(by
        simpa [graphOutDegreeWords_length] using u.isLt) =
      (H.outNeighbors u).card :=
    graphOutDegreeWords_at H u
  have hprefixθ : PrefixFilled (graphOutDegreeWords H)
      (θ.arrs "graph.degree") (u.val + 1) := by
    have hlt : u.val < (graphOutDegreeWords H).length := by
      simpa [graphOutDegreeWords_length] using u.isLt
    have hstep := PrefixFilled.step
      (graphOutDegreeWords H)
      (υ.arrs "graph.degree") u.val hprefixυ hlt
    simpa [θ, Env.setArr, htarget] using hstep
  have huθ : θ.vars "graph.u" = u.val := by
    simpa [θ] using huυ
  have hnextB : u.val + 1 < B := by
    have hnB : n < B :=
      (n.le_mul_self).trans_lt hNB
    omega
  have hnextEval :
      (Expr.add (.var "graph.u") (.lit 1)).evalB B θ =
        some (u.val + 1) := by
    have hleft : (Expr.var "graph.u").evalB B θ =
        some u.val := by
      simpa only [huθ] using
        (evalB_var (B := B) (σ := θ)
          (x := "graph.u") (by simpa only [huθ] using huB))
    have hright : (Expr.lit 1).evalB B θ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin hleft hright
        (show Bop.add.apply u.val 1 < B by
          simpa only [huθ, Bop.apply_add] using hnextB))
  let τ := θ.setVar "graph.u" (u.val + 1)
  have hrInc : Run B
      (.assign "graph.u"
        (.add (.var "graph.u") (.lit 1))) θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnextEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [degreeStep, Nat.add_assoc] using
      (hrScan.seq (hrStore.seq hrInc))
  · simpa [τ] using hprefixθ
  · simp [τ, Env.setVar]
  · simpa [τ, θ] using hnυ
  · simpa [τ, θ, Env.setArr] using hsrcυ
  · exact (hrInc.frame_inp (by decide)).trans
      ((hrStore.frame_inp (by decide)).trans
        (hrScan.frame_inp (by decide)))
  · exact (hrInc.out_eq (by decide)).trans
      ((hrStore.out_eq (by decide)).trans houtυ)

end GraphDegreeUnrestrictedStoreRAM
end FairDivision.FE.Hardness
