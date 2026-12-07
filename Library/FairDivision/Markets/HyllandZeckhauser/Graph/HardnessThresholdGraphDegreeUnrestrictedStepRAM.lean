import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdOutDegreeStepRAM
import Mathlib.Tactic

/-!
# One degree scan step for an arbitrary parsed FE graph

The existing fixed source command accumulates zero/one edge cells.
For an arbitrary graph its partial count is at most the full degree,
which is at most the vertex count. The larger graph-square word bound
therefore permits the same physical step without assuming degree ≤2.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace GraphDegreeUnrestrictedStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def outDegreeStep : Com :=
  .seq
    (.assign "graph.acc"
      (.add (.var "graph.acc")
        (.get "graph.edges"
          (.add
            (.mul (.var "graph.u") (.var "graph.n"))
            (.var "graph.j")))))
    (.assign "graph.j"
      (.add (.var "graph.j") (.lit 1)))

theorem outDegreeStep_run {n : ℕ}
    (G : ThresholdGraph n)
    (B : ℕ) (hB : 3 < B) (hNB : n * n < B)
    (u : Fin n)
    (i : ℕ) (hi : i < n)
    (σ : Env)
    (harr : σ.arrs "graph.edges" = graphEdgeWords G)
    (hn : σ.vars "graph.n" = n)
    (hu : σ.vars "graph.u" = u.val)
    (hj : σ.vars "graph.j" = i)
    (hacc : σ.vars "graph.acc" =
      outDegreePrefix n (graphEdgeWords G) u i) :
    ∃ τ, Run B outDegreeStep σ τ 13 ∧
      τ.vars "graph.acc" =
        outDegreePrefix n (graphEdgeWords G) u (i + 1) ∧
      τ.vars "graph.j" = i + 1 ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.u" = u.val ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.out = σ.out := by
  let idx := u.val * n + i
  let w := (graphEdgeWords G).getD idx 0
  have hidxBound : idx < n * n := by
    have hu1 : u.val + 1 ≤ n := Nat.succ_le_iff.mpr u.isLt
    have hlast : (u.val + 1) * n ≤ n * n :=
      Nat.mul_le_mul_right n hu1
    have hfirst : idx < (u.val + 1) * n := by
      dsimp [idx]
      calc
        u.val * n + i < u.val * n + n :=
          Nat.add_lt_add_left hi _
        _ = (u.val + 1) * n := by ring
    exact hfirst.trans_le hlast
  have hidxB : idx < B := hidxBound.trans hNB
  have hnB : n < B := (n.le_mul_self).trans_lt hNB
  have huB : u.val < B := u.isLt.trans hnB
  have hiB : i < B := hi.trans hnB
  have hprodB : u.val * n < B := by
    have : u.val * n ≤ idx := Nat.le_add_right _ _
    exact this.trans_lt hidxB
  have hvalU : (Expr.var "graph.u").evalB B σ =
      some u.val := by
    have h := evalB_var (B := B) (σ := σ)
      (x := "graph.u") (by simpa [hu] using huB)
    simpa only [hu] using h
  have hvalN : (Expr.var "graph.n").evalB B σ =
      some n := by
    have h := evalB_var (B := B) (σ := σ)
      (x := "graph.n") (by simpa [hn] using hnB)
    simpa only [hn] using h
  have hvalJ : (Expr.var "graph.j").evalB B σ =
      some i := by
    have h := evalB_var (B := B) (σ := σ)
      (x := "graph.j") (by simpa [hj] using hiB)
    simpa only [hj] using h
  have hprod :
      (Expr.mul (.var "graph.u") (.var "graph.n")).evalB B σ =
        some (u.val * n) := by
    simpa only [Expr.mul_def, Bop.apply_mul] using
      (evalB_bin (op := .mul) hvalU hvalN
        (by simpa only [Bop.apply_mul] using hprodB))
  have hindex :
      (Expr.add
        (.mul (.var "graph.u") (.var "graph.n"))
        (.var "graph.j")).evalB B σ =
        some idx := by
    simpa only [Expr.add_def, Bop.apply_add, idx] using
      (evalB_bin (op := .add) hprod hvalJ
        (by simpa only [Bop.apply_add, idx] using hidxB))
  have hidxArr : idx < (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length] using hidxBound
  have hw : w = (graphEdgeWords G)[idx] := by
    dsimp only [w]
    exact List.getD_eq_getElem _ _ hidxArr
  have hgetSome :
      (σ.arrs "graph.edges")[idx]? = some w := by
    rw [harr, hw]
    exact List.getElem?_eq_getElem hidxArr
  have hwLe : w ≤ 1 := by
    rw [hw]
    exact graphEdgeWords_bound G
      (graphEdgeWords G)[idx] (List.getElem_mem hidxArr)
  have hwB : w < B := by omega
  have hget :
      (Expr.get "graph.edges"
        (.add (.mul (.var "graph.u") (.var "graph.n"))
          (.var "graph.j"))).evalB B σ = some w :=
    evalB_get hindex hgetSome hwB
  have hdegreeBound :
      (G.outNeighbors u).card ≤ n := by
    calc
      (G.outNeighbors u).card ≤
          (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have haccLe :
      outDegreePrefix n (graphEdgeWords G) u i ≤ n := by
    calc
      outDegreePrefix n (graphEdgeWords G) u i ≤
          outDegreePrefix n (graphEdgeWords G) u n :=
        outDegreePrefix_mono n _ u (Nat.le_of_lt hi)
      _ = (G.outNeighbors u).card := by
        rw [outDegreePrefix_full, numericOutDegree_graphEdgeWords]
      _ ≤ n := hdegreeBound
  have haccB : σ.vars "graph.acc" < B := by
    rw [hacc]
    omega
  have hvalAcc : (Expr.var "graph.acc").evalB B σ =
      some (outDegreePrefix n (graphEdgeWords G) u i) := by
    simpa only [hacc] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.acc") haccB)
  have hnextLe :
      outDegreePrefix n (graphEdgeWords G) u (i + 1) ≤ n := by
    calc
      outDegreePrefix n (graphEdgeWords G) u (i + 1) ≤
          outDegreePrefix n (graphEdgeWords G) u n :=
        outDegreePrefix_mono n _ u (by omega)
      _ = (G.outNeighbors u).card := by
        rw [outDegreePrefix_full, numericOutDegree_graphEdgeWords]
      _ ≤ n := hdegreeBound
  have hsumB :
      outDegreePrefix n (graphEdgeWords G) u i + w < B := by
    rw [outDegreePrefix_succ] at hnextLe
    have hs : outDegreePrefix n (graphEdgeWords G) u i + w ≤ n := by
      simpa [w, idx] using hnextLe
    omega
  have hsum :
      (Expr.add (.var "graph.acc")
        (.get "graph.edges"
          (.add
            (.mul (.var "graph.u") (.var "graph.n"))
            (.var "graph.j")))).evalB B σ =
        some (outDegreePrefix n (graphEdgeWords G) u i + w) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      (evalB_bin (op := .add) hvalAcc hget
        (by simpa only [Bop.apply_add] using hsumB))
  let υ := σ.setVar "graph.acc"
    (outDegreePrefix n (graphEdgeWords G) u i + w)
  have hrAcc : Run B
      (.assign "graph.acc"
        (.add (.var "graph.acc")
          (.get "graph.edges"
            (.add
              (.mul (.var "graph.u") (.var "graph.n"))
              (.var "graph.j")))))
      σ υ 9 := by
    simpa [υ, Expr.size] using (Run.assign hsum)
  have hjυ : υ.vars "graph.j" = i := by
    simpa [υ, Env.setVar] using hj
  have hjυB : υ.vars "graph.j" < B := by
    rw [hjυ]
    exact hiB
  have hvalJυ : (Expr.var "graph.j").evalB B υ =
      some i := by
    simpa only [hjυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "graph.j") hjυB)
  have hone : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  have hiNextB : i + 1 < B := by omega
  have hnext :
      (Expr.add (.var "graph.j") (.lit 1)).evalB B υ =
        some (i + 1) := by
    simpa only [Expr.add_def, Bop.apply_add] using
      (evalB_bin (op := .add) hvalJυ hone
        (by simpa only [Bop.apply_add] using hiNextB))
  let τ := υ.setVar "graph.j" (i + 1)
  have hrInc : Run B
      (.assign "graph.j"
        (.add (.var "graph.j") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [outDegreeStep] using (hrAcc.seq hrInc)
  · change outDegreePrefix n (graphEdgeWords G) u i + w =
        outDegreePrefix n (graphEdgeWords G) u (i + 1)
    rw [outDegreePrefix_succ]
  · simp [τ, Env.setVar]
  · simpa [τ, υ, Env.setVar] using hn
  · simpa [τ, υ, Env.setVar] using hu
  · simpa [τ, υ] using harr
  · rfl

end GraphDegreeUnrestrictedStepRAM
end FairDivision.FE.Hardness
