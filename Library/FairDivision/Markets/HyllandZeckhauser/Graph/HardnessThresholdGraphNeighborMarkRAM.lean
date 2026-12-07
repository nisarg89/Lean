import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborSelectProgram
import Mathlib.Tactic

/-!
# One bounded target-register update in the neighbor scan

At the current graph column, the nested test of prefix rank and edge
bit changes the target register precisely at the selected neighbor.
All other row-scan state is framed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NeighborSelectProgram

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM

theorem markSelectedNeighbor_run {n : ℕ}
    (G : ThresholdGraph n) (u : Fin n)
    (r : Fin (G.outNeighbors u).card)
    (i : ℕ) (hi : i < n)
    (B : ℕ) (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (σ : Env)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hn : σ.vars "graph.n" = n)
    (hu : σ.vars "graph.u" = u.val)
    (hj : σ.vars "graph.j" = i)
    (hacc : σ.vars "graph.acc" =
      outDegreePrefix n (graphEdgeWords G) u i)
    (hrank : σ.vars "descriptor.rank" = r.val) :
    ∃ υ, Run B markSelectedNeighbor σ υ 40 ∧
      υ.vars "descriptor.target" =
        (if i = (selectedOutgoingNeighbor G u r).val
        then i else σ.vars "descriptor.target") ∧
      υ.vars "graph.acc" = σ.vars "graph.acc" ∧
      υ.vars "graph.j" = i ∧
      υ.vars "graph.n" = n ∧
      υ.vars "graph.u" = u.val ∧
      υ.vars "descriptor.rank" = r.val ∧
      υ.arrs "graph.edges" = graphEdgeWords G ∧
      υ.inp = σ.inp ∧ υ.out = σ.out := by
  let idx := u.val * n + i
  let w := (graphEdgeWords G).getD idx 0
  have hidx : idx < n * n := by
    have hrow : idx < (u.val + 1) * n := by
      dsimp [idx]
      nlinarith [hi]
    have hrows : (u.val + 1) * n ≤ n * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_iff.mpr u.isLt)
    exact hrow.trans_le hrows
  have hnB : n < B := by omega
  have hiB : i < B := hi.trans hnB
  have huB : u.val < B := u.isLt.trans hnB
  have hidxB : idx < B := by omega
  have hprodB : u.val * n < B := by
    have := Nat.le_add_right (u.val * n) i
    exact this.trans_lt hidxB
  have hvalU : (Expr.var "graph.u").evalB B σ =
      some u.val := by
    simpa only [hu] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.u")
        (by simpa only [hu] using huB))
  have hvalN : (Expr.var "graph.n").evalB B σ =
      some n := by
    simpa only [hn] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.n")
        (by simpa only [hn] using hnB))
  have hvalJ : (Expr.var "graph.j").evalB B σ =
      some i := by
    simpa only [hj] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.j")
        (by simpa only [hj] using hiB))
  have hprod :
      (Expr.mul (.var "graph.u") (.var "graph.n")).evalB B σ =
        some (u.val * n) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) hvalU hvalN hprodB)
  have hindex : edgeIndexExpr.evalB B σ = some idx := by
    simpa [edgeIndexExpr, idx, Bop.apply_add] using
      (evalB_bin (op := .add) hprod hvalJ hidxB)
  have hidxArr : idx < (graphEdgeWords G).length := by
    simpa [graphEdgeWords_length] using hidx
  have hgetSome :
      (σ.arrs "graph.edges")[idx]? = some w := by
    rw [hedges]
    simp only [w, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hidxArr]
    rfl
  have hwLe : w ≤ 1 := by
    let ji : Fin n := ⟨i, hi⟩
    simpa [w, idx, ji] using
      graphEdgeWord_at_row_le_one G u ji
  have hwB : w < B := by omega
  have hget : currentEdgeExpr.evalB B σ = some w := by
    exact evalB_get hindex hgetSome hwB
  have hprefixLe :
      outDegreePrefix n (graphEdgeWords G) u i ≤ n := by
    have hdeg : (G.outNeighbors u).card ≤ n := by
      simpa using Finset.card_le_univ (G.outNeighbors u)
    exact (outDegreePrefix_mono n _ u
      (Nat.le_of_lt hi)).trans
      (by rw [outDegreePrefix_full,
        numericOutDegree_graphEdgeWords]; exact hdeg)
  have haccB : σ.vars "graph.acc" < B := by
    rw [hacc]
    omega
  have hrankB : r.val < B := by
    have hdeg : (G.outNeighbors u).card ≤ n := by
      simpa using Finset.card_le_univ (G.outNeighbors u)
    omega
  have hvalAcc : (Expr.var "graph.acc").evalB B σ =
      some (outDegreePrefix n (graphEdgeWords G) u i) := by
    simpa only [hacc] using
      (evalB_var (B := B) (σ := σ)
        (x := "graph.acc") haccB)
  have hvalRank :
      (Expr.var "descriptor.rank").evalB B σ =
        some r.val := by
    simpa only [hrank] using
      (evalB_var (B := B) (σ := σ)
        (x := "descriptor.rank")
        (by simpa only [hrank] using hrankB))
  have houter :
      (Cond.eq (.var "graph.acc")
        (.var "descriptor.rank")).evalB B σ =
          some (outDegreePrefix n
            (graphEdgeWords G) u i == r.val) :=
    evalB_condEq hvalAcc hvalRank
  have hinner :
      (Cond.eq currentEdgeExpr (.lit 1)).evalB B σ =
        some (w == 1) :=
    evalB_condEq hget
      (evalB_lit (B := B) (σ := σ) (by omega))
  by_cases hhitRank :
      outDegreePrefix n (graphEdgeWords G) u i = r.val
  · by_cases hhitEdge : w = 1
    · let υ := σ.setVar "descriptor.target" i
      have hrAssign : Run B
          (.assign "descriptor.target" (.var "graph.j"))
          σ υ 2 := by
        simpa [υ, Expr.size] using Run.assign hvalJ
      have hrInner := Run.ite_true (b := .eq currentEdgeExpr (.lit 1)) (d := (.skip : Com))
        (by simpa [hhitEdge] using hinner) hrAssign
      have hrOuter := Run.ite_true (b := .eq (.var "graph.acc") (.var "descriptor.rank")) (d := (.skip : Com))
        (by simpa [hhitRank] using houter) hrInner
      have hselected : i =
          (selectedOutgoingNeighbor G u r).val := by
        have h := (outgoing_rank_hit_iff G u r
          ⟨i, hi⟩).1
          ⟨hhitRank, by simpa [w, idx] using hhitEdge⟩
        exact congrArg Fin.val h
      refine ⟨υ, by simpa [markSelectedNeighbor]
          using hrOuter.mono (by simp [Cond.size, Expr.size, currentEdgeExpr, edgeIndexExpr]), ?_,
        by simp [υ, Env.setVar],
        by simpa [υ, Env.setVar] using hj,
        by simpa [υ, Env.setVar] using hn,
        by simpa [υ, Env.setVar] using hu,
        by simpa [υ, Env.setVar] using hrank,
        by simpa [υ] using hedges,
        by simp [υ], by simp [υ]⟩
      simp [υ, Env.setVar, hselected]
    · have hnotSelected : i ≠
          (selectedOutgoingNeighbor G u r).val := by
        intro heq
        have h := (outgoing_rank_hit_iff G u r
          ⟨i, hi⟩).2 (Fin.ext heq)
        exact hhitEdge (by simpa [w, idx] using h.2)
      have hrInner := Run.ite_false (b := .eq currentEdgeExpr (.lit 1))
        (c := .assign "descriptor.target" (.var "graph.j"))
        (by simpa [hhitEdge] using hinner)
        (Run.skip (B := B) (σ := σ))
      have hrOuter := Run.ite_true (b := .eq (.var "graph.acc") (.var "descriptor.rank")) (d := (.skip : Com))
        (by simpa [hhitRank] using houter) hrInner
      refine ⟨σ, by simpa [markSelectedNeighbor]
          using hrOuter.mono (by simp [Cond.size, Expr.size, currentEdgeExpr, edgeIndexExpr]), ?_,
        rfl, hj, hn, hu, hrank,
        hedges, rfl, rfl⟩
      simp [hnotSelected]
  · have hnotSelected : i ≠
        (selectedOutgoingNeighbor G u r).val := by
      intro heq
      have h := (outgoing_rank_hit_iff G u r
        ⟨i, hi⟩).2 (Fin.ext heq)
      exact hhitRank h.1
    have hrOuter := Run.ite_false (b := .eq (.var "graph.acc") (.var "descriptor.rank"))
      (c := .ite (.eq currentEdgeExpr (.lit 1))
        (.assign "descriptor.target" (.var "graph.j"))
        .skip)
      (by simpa [hhitRank] using houter)
      (Run.skip (B := B) (σ := σ))
    refine ⟨σ, by simpa [markSelectedNeighbor]
        using hrOuter.mono (by simp [Cond.size, Expr.size, currentEdgeExpr, edgeIndexExpr]), ?_,
      rfl, hj, hn, hu, hrank,
      hedges, rfl, rfl⟩
    simp [hnotSelected]

end NeighborSelectProgram
end FairDivision.FE.Hardness
