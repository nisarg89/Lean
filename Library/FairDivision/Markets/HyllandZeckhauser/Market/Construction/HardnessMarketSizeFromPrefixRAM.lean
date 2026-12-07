import FairDivision.Markets.HyllandZeckhauser.Graph.HardnessThresholdGraphMarketReadyRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLocalWords
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketBlockPrefixWords
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Load the market size from the completed buyer prefix

The source-vertex count indexes the final buyer prefix entry. Its
value is exactly the market's common number of buyers and goods.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketBlockPrefixWords

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n)

def loadMarketSize : Com :=
  .assign "market.size"
    (.get "market.buyerPrefix" (.var "market.count"))

theorem loadMarketSize_run
    (B : ℕ)
    (hnB : n < B)
    (hmarketB : s.marketSize G < B)
    (σ : Env)
    (hcount : σ.vars "market.count" = n)
    (hprefix : σ.arrs "market.buyerPrefix" =
      s.buyerBlockPrefixWords G) :
    ∃ τ, Run B (loadMarketSize) σ τ 3 ∧
      τ.vars "market.size" = s.marketSize G ∧
      τ.vars "market.count" = n ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hidx : (Expr.var "market.count").evalB B σ =
      some n := by
    simpa only [hcount] using
      (evalB_var (B := B) (σ := σ)
        (x := "market.count")
        (by simpa only [hcount] using hnB))
  have hcell : (σ.arrs "market.buyerPrefix")[n]? =
      some (s.marketSize G) := by
    rw [hprefix]
    have hlt : n < (s.buyerBlockPrefixWords G).length := by
      simp [s.buyerBlockPrefixWords_length G]
    rw [List.getElem?_eq_getElem hlt]
    let counts := s.buyerLocalWords (n := n)
      (graphInDegreeWords G) (graphOutDegreeWords G)
    have hcounts : counts.length = n :=
      s.buyerLocalWords_length _ _
    have hIndex : n < counts.length + 1 := by rw [hcounts]; omega
    have hValue := prefixWords_at counts ⟨n, hIndex⟩
    exact congrArg some (hValue.trans (s.buyerLocalWords_total G))
  have hget : (Expr.get "market.buyerPrefix"
      (.var "market.count")).evalB B σ =
        some (s.marketSize G) :=
    evalB_get hidx hcell hmarketB
  let τ := σ.setVar "market.size" (s.marketSize G)
  have hr : Run B (loadMarketSize) σ τ 3 := by
    simpa [loadMarketSize, τ, Expr.size] using
      (Run.assign hget)
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · rw [hr.frame_var "market.count" (by decide)]
    exact hcount
  · simp [τ, Env.setVar]
  · exact hr.frame_inp (by decide)
  · exact hr.out_eq (by decide)

end ThresholdMarketScale
end FairDivision.FE.Hardness
