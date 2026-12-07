import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZHighBaseFromTables
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix

/-!
# One high-good base-array cell from market prefix and degree arrays

At a source vertex, the already prepared listed-good prefix is read once.
An admissible vertex has one or two outgoing edges, so a fixed branch adds
the corresponding literal low-plus-middle offset and stores the exact
high-good block base. The cursor then advances.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- One fixed-branch arithmetic expression for a possible local degree. -/
def highBaseValueExpr (o : ℕ) : Expr :=
  .add (.get "market.goodPrefix" (.var "hz.base.i"))
    (.lit (s.localHighOffset o))

/-- One fixed RAM step, independent of the graph's actual vertex labels. -/
def buildHighBaseStep : Com :=
  .seq
    (.ite
      (.eq (.get "graph.outdegree" (.var "hz.base.i"))
        (.lit 1))
      (.store "hz.highBases" (.var "hz.base.i")
        (s.highBaseValueExpr 1))
      (.store "hz.highBases" (.var "hz.base.i")
        (s.highBaseValueExpr 2)))
    (.assign "hz.base.i"
      (.add (.var "hz.base.i") (.lit 1)))

include hG in
/-- Store the base using the literal corresponding to the vertex's
actual outgoing degree. -/
private theorem storeHighBaseLiteral_run
    (v : Fin n) (B o : ℕ)
    (hnB : n < B) (hmarketB : s.marketSize G < B)
    (ho : (G.outNeighbors v).card = o)
    (σ : Env)
    (hi : σ.vars "hz.base.i" = v.val)
    (hdegree : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hgood : σ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G)
    (hfilled : PrefixFilled (s.highBlockBaseArray G)
      (σ.arrs "hz.highBases") v.val) :
    ∃ υ, Run B
        (.store "hz.highBases" (.var "hz.base.i")
          (s.highBaseValueExpr o)) σ υ 6 ∧
      PrefixFilled (s.highBlockBaseArray G)
        (υ.arrs "hz.highBases") (v.val + 1) ∧
      υ.vars "hz.base.i" = v.val ∧
      υ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      υ.arrs "market.goodPrefix" =
        s.goodBlockPrefixWords G ∧
      υ.inp = σ.inp ∧ υ.out = σ.out := by
  have hvB : v.val < B := v.isLt.trans hnB
  have hidx : (Expr.var "hz.base.i").evalB B σ =
      some v.val := by
    simpa [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "hz.base.i") (by simpa [hi] using hvB))
  let base := s.highGoodOffsetBase G v
  let «prefix» := (s.goodBlockPrefixWords G).getD v.val 0
  have hbaseEq : «prefix» + s.localHighOffset o = base := by
    have h := s.highBase_from_market_tables G v
    rw [graphOutDegreeWords_getD G v, ho] at h
    exact h
  have hbaseB : base < B := by
    have hblock := s.highGoodOffsetBase_block_bound G hG v
    dsimp [base]
    omega
  have hprefixB : «prefix» < B := by omega
  have hoffsetB : s.localHighOffset o < B := by omega
  have hvPrefix : v.val <
      (s.goodBlockPrefixWords G).length := by
    rw [s.goodBlockPrefixWords_length G]
    omega
  have hget :
      (σ.arrs "market.goodPrefix")[v.val]? =
        some «prefix» := by
    rw [hgood]
    rw [List.getElem?_eq_getElem hvPrefix]
    congr 1
    exact (List.getD_eq_getElem _ _ hvPrefix).symm
  have hprefixEval :
      (Expr.get "market.goodPrefix"
        (.var "hz.base.i")).evalB B σ =
        some «prefix» :=
    evalB_get hidx hget hprefixB
  have hvalue : (s.highBaseValueExpr o).evalB B σ =
      some base := by
    have hadd := evalB_bin (op := .add) hprefixEval
      (evalB_lit (B := B) (σ := σ) hoffsetB)
      (by simpa [Bop.apply_add, hbaseEq] using hbaseB)
    simpa [highBaseValueExpr, hbaseEq,
      Bop.apply_add] using hadd
  have hdst : v.val <
      (σ.arrs "hz.highBases").length := by
    simpa [hfilled.1, s.highBlockBaseArray_length G]
      using v.isLt
  let υ := σ.setArr "hz.highBases" v.val base
  have hrun : Run B
      (.store "hz.highBases" (.var "hz.base.i")
        (s.highBaseValueExpr o)) σ υ 6 := by
    simpa [υ, highBaseValueExpr, Expr.size] using
      (Run.store hidx hvalue hdst)
  have hcell :
      (s.highBlockBaseArray G)[v.val]'(by
        simpa [s.highBlockBaseArray_length G]
          using v.isLt) = base :=
    s.highBlockBaseArray_at G v
  have hfilledυ : PrefixFilled
      (s.highBlockBaseArray G)
      (υ.arrs "hz.highBases") (v.val + 1) := by
    simpa [υ, Env.setArr, hcell] using
      (PrefixFilled.step
        (s.highBlockBaseArray G)
        (σ.arrs "hz.highBases") v.val
        hfilled (by
          simpa [s.highBlockBaseArray_length G]
            using v.isLt))
  refine ⟨υ, hrun, hfilledυ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [υ] using hi
  · rw [hrun.frame_arr "graph.outdegree" (by simp [Com.warrs])]
    exact hdegree
  · rw [hrun.frame_arr "market.goodPrefix" (by simp [Com.warrs])]
    exact hgood
  · exact hrun.frame_inp (by simp [Com.reads])
  · rfl

include hG in
/-- The degree test chooses the correct literal offset, stores one exact
high-base cell, and advances the vertex cursor. -/
theorem buildHighBaseStep_run
    (v : Fin n) (B : ℕ)
    (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B)
    (σ : Env)
    (hi : σ.vars "hz.base.i" = v.val)
    (hdegree : σ.arrs "graph.outdegree" =
      graphOutDegreeWords G)
    (hgood : σ.arrs "market.goodPrefix" =
      s.goodBlockPrefixWords G)
    (hfilled : PrefixFilled (s.highBlockBaseArray G)
      (σ.arrs "hz.highBases") v.val) :
    ∃ τ, Run B (s.buildHighBaseStep)
        σ τ 15 ∧
      PrefixFilled (s.highBlockBaseArray G)
        (τ.arrs "hz.highBases") (v.val + 1) ∧
      τ.vars "hz.base.i" = v.val + 1 ∧
      τ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
      τ.arrs "market.goodPrefix" =
        s.goodBlockPrefixWords G ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hvB : v.val < B := by omega
  have hidx : (Expr.var "hz.base.i").evalB B σ =
      some v.val := by
    simpa [hi] using
      (evalB_var (B := B) (σ := σ)
        (x := "hz.base.i") (by simpa [hi] using hvB))
  have hget :
      (σ.arrs "graph.outdegree")[v.val]? =
        some (G.outNeighbors v).card := by
    rw [hdegree]
    have hv : v.val <
        (graphOutDegreeWords G).length := by
      simpa [graphOutDegreeWords_length] using v.isLt
    rw [List.getElem?_eq_getElem hv]
    congr 1
    exact graphOutDegreeWords_at G v
  have hdegreeB : (G.outNeighbors v).card < B := by
    have h := (hG.2.2 v).2
    omega
  have hdegreeEval :
      (Expr.get "graph.outdegree"
        (.var "hz.base.i")).evalB B σ =
        some (G.outNeighbors v).card :=
    evalB_get hidx hget hdegreeB
  have hcond :
      (Cond.eq
        (.get "graph.outdegree" (.var "hz.base.i"))
        (.lit 1)).evalB B σ =
        some ((G.outNeighbors v).card == 1) := by
    exact evalB_condEq hdegreeEval
      (evalB_lit (B := B) (σ := σ)
        (by omega : 1 < B))
  have hnextB : v.val + 1 < B := by omega
  rcases localHighOffset_degree_cases G hG v with
    hdegreeOne | hdegreeTwo
  · obtain ⟨υ, hstore, hfilledυ, hiυ,
      hdegreeυ, hgoodυ, hinpυ, houtυ⟩ :=
      s.storeHighBaseLiteral_run G hG v B 1
        (by omega) hmarketB hdegreeOne
        σ hi hdegree hgood hfilled
    have htrue :
        (Cond.eq
          (.get "graph.outdegree" (.var "hz.base.i"))
          (.lit 1)).evalB B σ = some true := by
      simpa [hdegreeOne] using hcond
    have hbranch := Run.ite_true
      (d := .store "hz.highBases"
        (.var "hz.base.i") (s.highBaseValueExpr 2))
      htrue hstore
    let τ := υ.setVar "hz.base.i" (v.val + 1)
    have hnext :
        (Expr.add (.var "hz.base.i") (.lit 1)).evalB B υ =
          some (v.val + 1) := by
      simpa [hiυ, Bop.apply_add] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "hz.base.i")
            (by rw [hiυ]; exact hvB))
          (evalB_lit (B := B) (σ := υ)
            (by omega : 1 < B))
          (by simpa [hiυ, Bop.apply_add] using hnextB))
    have hbump : Run B
        (.assign "hz.base.i"
          (.add (.var "hz.base.i") (.lit 1)))
        υ τ 4 := by
      simpa [τ] using Run.assign hnext
    refine ⟨τ, ?_, by simpa [τ] using hfilledυ,
      by simp [τ], by simpa [τ] using hdegreeυ,
      by simpa [τ] using hgoodυ, ?_, ?_⟩
    · simpa [buildHighBaseStep] using
        hbranch.seq hbump
    · rw [hbump.frame_inp (by decide), hinpυ]
    · rw [hbump.out_eq (by decide), houtυ]
  · obtain ⟨υ, hstore, hfilledυ, hiυ,
      hdegreeυ, hgoodυ, hinpυ, houtυ⟩ :=
      s.storeHighBaseLiteral_run G hG v B 2
        (by omega) hmarketB hdegreeTwo
        σ hi hdegree hgood hfilled
    have hfalse :
        (Cond.eq
          (.get "graph.outdegree" (.var "hz.base.i"))
          (.lit 1)).evalB B σ = some false := by
      simpa [hdegreeTwo] using hcond
    have hbranch := Run.ite_false
      (c := .store "hz.highBases"
        (.var "hz.base.i") (s.highBaseValueExpr 1))
      hfalse hstore
    let τ := υ.setVar "hz.base.i" (v.val + 1)
    have hnext :
        (Expr.add (.var "hz.base.i") (.lit 1)).evalB B υ =
          some (v.val + 1) := by
      simpa [hiυ, Bop.apply_add] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "hz.base.i")
            (by rw [hiυ]; exact hvB))
          (evalB_lit (B := B) (σ := υ)
            (by omega : 1 < B))
          (by simpa [hiυ, Bop.apply_add] using hnextB))
    have hbump : Run B
        (.assign "hz.base.i"
          (.add (.var "hz.base.i") (.lit 1)))
        υ τ 4 := by
      simpa [τ] using Run.assign hnext
    refine ⟨τ, ?_, by simpa [τ] using hfilledυ,
      by simp [τ], by simpa [τ] using hdegreeυ,
      by simpa [τ] using hgoodυ, ?_, ?_⟩
    · simpa [buildHighBaseStep] using
        hbranch.seq hbump
    · rw [hbump.frame_inp (by decide), hinpυ]
    · rw [hbump.out_eq (by decide), houtυ]

end ThresholdMarketScale
end FairDivision.FE.Hardness
