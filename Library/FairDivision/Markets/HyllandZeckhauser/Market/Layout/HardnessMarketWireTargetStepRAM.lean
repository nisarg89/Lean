import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketWireRankRAM
import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphNeighborSelectLoopRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# One wire-buyer target word

At local wire ordinal `t`, the program computes `t mod outdegree`,
scans the source graph row for that ordered neighbor, stores its vertex
number in the target array, and advances both wire and output cursors.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketWireRankRAM NeighborSelectProgram
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)
    (v : Fin n)

def writeWireTargetStep : Com :=
  .seq assignWireRank
    (.seq selectOutgoingNeighbor
      (.seq
        (.store "descriptor.buyerTarget"
          (.var "descriptor.i")
          (.var "descriptor.target"))
        (.seq
          (.assign "descriptor.i"
            (.add (.var "descriptor.i") (.lit 1)))
          (.assign "descriptor.wireIndex"
            (.add (.var "descriptor.wireIndex")
              (.lit 1))))))

def wireTargetStepCost (n : ℕ) : ℕ :=
  (1 + wireRankExpr.size) + (57 * n + 8) +
    3 + 4 + 4

include hG in
theorem writeWireTargetStep_run
    (t : Fin (s.wireMultiplicity *
      (G.outNeighbors v).card))
    (B : ℕ) (hB : 3 < B)
    (hNB : n * n + n + 1 < B)
    (hN : (s.buyerBlockTargetWords G v).length < B)
    (hwireB : s.wireMultiplicity *
      (G.outNeighbors v).card < B)
    (σ : Env)
    (hedges : σ.arrs "graph.edges" = graphEdgeWords G)
    (hgraphN : σ.vars "graph.n" = n)
    (hgraphU : σ.vars "graph.u" = v.val)
    (hdegree : σ.vars "market.outdeg" =
      (G.outNeighbors v).card)
    (hwire : σ.vars "descriptor.wireIndex" = t.val)
    (hcursor : σ.vars "descriptor.i" =
      s.buyerGroupStart G v .wire + t.val)
    (hprefix : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .wire + t.val)) :
    ∃ τ, Run B writeWireTargetStep
        σ τ (wireTargetStepCost n) ∧
      PrefixFilled
        (s.buyerBlockTargetWords G v)
        (τ.arrs "descriptor.buyerTarget")
        (s.buyerGroupStart G v .wire + t.val + 1) ∧
      τ.vars "descriptor.i" =
        s.buyerGroupStart G v .wire + t.val + 1 ∧
      τ.vars "descriptor.wireIndex" = t.val + 1 ∧
      τ.arrs "graph.edges" = graphEdgeWords G ∧
      τ.vars "graph.n" = n ∧
      τ.vars "graph.u" = v.val ∧
      τ.vars "market.outdeg" =
        (G.outNeighbors v).card ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let o := (G.outNeighbors v).card
  have hoPos : 0 < o := by
    simpa [o] using (hG.2.2 v).1
  let rank : Fin o := ⟨t.val % o, Nat.mod_lt _ hoPos⟩
  have htB : t.val < B := t.isLt.trans hwireB
  have hoB : o < B := by
    have hoLe : o ≤ n := by
      simpa [o] using Finset.card_le_univ (G.outNeighbors v)
    omega
  let σ₁ := σ.setVar "descriptor.rank" rank.val
  have hrRank : Run B assignWireRank σ σ₁
      (1 + wireRankExpr.size) := by
    simpa [σ₁, rank] using
      assignWireRank_run B t.val o σ
        hwire hdegree htB hoB
  have hpreSelect :
      σ₁.arrs "graph.edges" = graphEdgeWords G ∧
      σ₁.vars "graph.n" = n ∧
      σ₁.vars "graph.u" = v.val ∧
      σ₁.vars "descriptor.rank" = rank.val := by
    simp [σ₁, Env.setVar, hedges,
      hgraphN, hgraphU]
  obtain ⟨σ₂, hrSelect, htarget₂,
    hedges₂, hgraphN₂, hgraphU₂,
    hrank₂, hin₂, hout₂⟩ :=
    (selectOutgoingNeighbor_spec G hG v rank
      B hB hNB) σ₁ hpreSelect
  have hcursor₂ : σ₂.vars "descriptor.i" =
      s.buyerGroupStart G v .wire + t.val := by
    rw [hrSelect.frame_var "descriptor.i" (by decide)]
    simpa [σ₁, Env.setVar] using hcursor
  have hwire₂ : σ₂.vars "descriptor.wireIndex" =
      t.val := by
    rw [hrSelect.frame_var "descriptor.wireIndex" (by decide)]
    simpa [σ₁, Env.setVar] using hwire
  have hdegree₂ : σ₂.vars "market.outdeg" = o := by
    rw [hrSelect.frame_var "market.outdeg" (by decide)]
    simpa [σ₁, Env.setVar] using hdegree
  have hprefix₂ : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ₂.arrs "descriptor.buyerTarget")
      (s.buyerGroupStart G v .wire + t.val) := by
    rw [hrSelect.frame_arr "descriptor.buyerTarget"
      (by decide)]
    simpa [σ₁] using hprefix
  let pos := s.buyerGroupStart G v .wire + t.val
  have hposTarget : pos <
      (s.buyerBlockTargetWords G v).length := by
    have hbound := s.buyerGroupEnd_le G v .wire
    rw [s.buyerBlockTargetWords_length G v]
    have ht := t.isLt
    simpa [pos, buyerGroupSize] using
      (Nat.add_lt_add_left ht
        (s.buyerGroupStart G v .wire)).trans_le hbound
  have hposB : pos < B := by
    exact hposTarget.trans hN
  have htargetB : (selectedOutgoingNeighbor G v rank).val < B :=
    (selectedOutgoingNeighbor G v rank).isLt.trans
      (by omega : n < B)
  have hindexEval : (Expr.var "descriptor.i").evalB B σ₂ =
      some pos := by
    simpa only [hcursor₂, pos] using
      (evalB_var (B := B) (σ := σ₂)
        (x := "descriptor.i")
        (by simpa only [hcursor₂, pos] using hposB))
  have hvalueEval :
      (Expr.var "descriptor.target").evalB B σ₂ =
        some (selectedOutgoingNeighbor G v rank).val := by
    simpa only [htarget₂] using
      (evalB_var (B := B) (σ := σ₂)
        (x := "descriptor.target")
        (by simpa only [htarget₂] using htargetB))
  have hposArr : pos <
      (σ₂.arrs "descriptor.buyerTarget").length := by
    simpa [hprefix₂.1] using hposTarget
  let σ₃ := σ₂.setArr "descriptor.buyerTarget"
    pos (selectedOutgoingNeighbor G v rank).val
  have hrStore : Run B
      (.store "descriptor.buyerTarget"
        (.var "descriptor.i")
        (.var "descriptor.target"))
      σ₂ σ₃ 3 := by
    simpa [σ₃, Expr.size] using
      (Run.store hindexEval hvalueEval hposArr)
  have hexpected :
      (s.buyerBlockTargetWords G v)[pos]'hposTarget =
        (selectedOutgoingNeighbor G v rank).val := by
    simpa [pos, rank, o] using
      s.buyerBlockTarget_at_wire G v t
  have hprefix₃ : PrefixFilled
      (s.buyerBlockTargetWords G v)
      (σ₃.arrs "descriptor.buyerTarget")
      (pos + 1) := by
    simpa [σ₃, Env.setArr, hexpected] using
      (PrefixFilled.step
        (s.buyerBlockTargetWords G v)
        (σ₂.arrs "descriptor.buyerTarget")
        pos (by simpa [pos] using hprefix₂)
        hposTarget)
  have hnextB : pos + 1 < B := by
    have hbound := s.buyerGroupEnd_le G v .wire
    have ht := t.isLt
    have : pos + 1 ≤
        (s.buyerBlockTargetWords G v).length := by
      rw [s.buyerBlockTargetWords_length G v]
      simp only [buyerGroupSize] at hbound
      dsimp only [pos]
      omega
    omega
  have hcursor₃ : σ₃.vars "descriptor.i" = pos := by
    simpa [σ₃, pos] using hcursor₂
  have hcursorEval :
      (Expr.add (.var "descriptor.i") (.lit 1)).evalB
        B σ₃ = some (pos + 1) := by
    have hleft : (Expr.var "descriptor.i").evalB B σ₃ =
        some pos := by
      simpa only [hcursor₃] using
        (evalB_var (B := B) (σ := σ₃)
          (x := "descriptor.i")
          (by simpa only [hcursor₃] using hposB))
    have hright : (Expr.lit 1).evalB B σ₃ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright hnextB)
  let σ₄ := σ₃.setVar "descriptor.i" (pos + 1)
  have hrCursor : Run B
      (.assign "descriptor.i"
        (.add (.var "descriptor.i") (.lit 1)))
      σ₃ σ₄ 4 := by
    simpa [σ₄, Expr.size] using
      Run.assign hcursorEval
  have hwire₄ : σ₄.vars "descriptor.wireIndex" =
      t.val := by
    rw [hrCursor.frame_var "descriptor.wireIndex"
      (by decide)]
    simpa [σ₃] using hwire₂
  have hwireNextB : t.val + 1 < B := by omega
  have hwireEval :
      (Expr.add (.var "descriptor.wireIndex")
        (.lit 1)).evalB B σ₄ = some (t.val + 1) := by
    have hleft :
        (Expr.var "descriptor.wireIndex").evalB B σ₄ =
          some t.val := by
      simpa only [hwire₄] using
        (evalB_var (B := B) (σ := σ₄)
          (x := "descriptor.wireIndex")
          (by simpa only [hwire₄] using htB))
    have hright : (Expr.lit 1).evalB B σ₄ = some 1 :=
      evalB_lit (by omega)
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hleft hright hwireNextB)
  let τ := σ₄.setVar "descriptor.wireIndex"
    (t.val + 1)
  have hrWire : Run B
      (.assign "descriptor.wireIndex"
        (.add (.var "descriptor.wireIndex") (.lit 1)))
      σ₄ τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign hwireEval
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [writeWireTargetStep,
      wireTargetStepCost, Nat.add_assoc] using
      (hrRank.seq (hrSelect.seq
        (hrStore.seq (hrCursor.seq hrWire))))
  · simpa [τ, σ₄, pos] using hprefix₃
  · simp [τ, σ₄, Env.setVar, pos]
  · simp [τ, Env.setVar]
  · simpa [τ, σ₄, σ₃] using hedges₂
  · simpa [τ, σ₄, σ₃, Env.setVar] using hgraphN₂
  · simpa [τ, σ₄, σ₃, Env.setVar] using hgraphU₂
  · simpa [τ, σ₄, σ₃, Env.setVar, o] using hdegree₂
  · exact (hrWire.frame_inp (by decide)).trans
      ((hrCursor.frame_inp (by decide)).trans
        ((hrStore.frame_inp (by decide)).trans
          (hin₂.trans
            (hrRank.frame_inp (by decide)))))
  · exact (hrWire.out_eq (by decide)).trans
      ((hrCursor.out_eq (by decide)).trans
        ((hrStore.out_eq (by decide)).trans
          (hout₂.trans (hrRank.out_eq (by decide)))))

end ThresholdMarketScale
end FairDivision.FE.Hardness
