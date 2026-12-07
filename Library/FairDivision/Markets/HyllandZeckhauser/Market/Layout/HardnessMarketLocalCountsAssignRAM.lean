import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountUniformBound
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# Costed FE local market-population arithmetic

Given the two graph-degree words in registers, these two fixed IMP+
assignments compute the exact buyer and listed-good block sizes for
one vertex.  The uniform intermediate-word bound depends only on the
fixed market scale.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalCountsAssignRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketLocalCountExpr

variable (s : ThresholdMarketScale)

/-- Set the two local block-size registers. -/
def assignLocalCounts : Com :=
  .seq
    (.assign "market.bcount" (buyerCountExpr s))
    (.assign "market.gcount" (goodCountExpr s))

theorem assignLocalCounts_run
    (B h o : ℕ) (σ : Env)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    ∃ τ, Run B (assignLocalCounts s) σ τ
      (2 + (buyerCountExpr s).size +
        (goodCountExpr s).size) ∧
      τ.vars "market.bcount" = s.listedBuyersAt h o ∧
      τ.vars "market.gcount" = s.listedGoodsAt o ∧
      τ.vars "market.indeg" = h ∧
      τ.vars "market.outdeg" = o ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  have hbuyerMax :=
    buyerCountExpr_uniformBound s σ h o B
      hh ho hh2 ho2 hB
  have hbuyerEval :=
    buyerCountExpr_evalB s σ B h o
      hh ho hbuyerMax
  let υ := σ.setVar "market.bcount"
    (s.listedBuyersAt h o)
  have hrBuyer : Run B
      (.assign "market.bcount" (buyerCountExpr s))
      σ υ (1 + (buyerCountExpr s).size) := by
    simpa [υ] using (Run.assign hbuyerEval)
  have hhυ : υ.vars "market.indeg" = h := by
    simpa [υ, Env.setVar] using hh
  have hoυ : υ.vars "market.outdeg" = o := by
    simpa [υ, Env.setVar] using ho
  have hgoodMax :=
    goodCountExpr_uniformBound s υ h o B
      hoυ hh2 ho2 hB
  have hgoodEval :=
    goodCountExpr_evalB s υ B o
      hoυ hgoodMax
  let τ := υ.setVar "market.gcount"
    (s.listedGoodsAt o)
  have hrGood : Run B
      (.assign "market.gcount" (goodCountExpr s))
      υ τ (1 + (goodCountExpr s).size) := by
    simpa [τ] using (Run.assign hgoodEval)
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hClock : (1+(buyerCountExpr s).size)+(1+(goodCountExpr s).size)=
        2+(buyerCountExpr s).size+(goodCountExpr s).size := by omega
    simpa only [assignLocalCounts,hClock] using hrBuyer.seq hrGood
  · simp [τ, υ, Env.setVar]
  · simp [τ, Env.setVar]
  · simp [τ, Env.setVar, hhυ]
  · simp [τ, Env.setVar, hoυ]
  · rfl
  · rfl
  · rfl

end MarketLocalCountsAssignRAM
end FairDivision.FE.Hardness
