import Algorithms.Complexity.WordPrograms.HardnessBoundedPureExpr
import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountExpr

/-!
# Bounded evaluation of the FE local block formulas

The two fixed population expressions are pure arithmetic.  A bound on
their largest intermediate value therefore certifies the exact result
in bounded IMP+ semantics.  Uniform bounds from degree promises are
proved in the next layer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalCountExpr

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open BoundedPureExpr

variable (s : ThresholdMarketScale)

theorem buyerCountExpr_pure :
    BoundedPureExpr.Expr.IsPure (buyerCountExpr s) := by
  simp [buyerCountExpr, lowerExpr, upperExpr,
    floorExpr, wireExpr, floorAnchorExpr,
    upperAnchorExpr, indeg, outdeg, k, r,
    BoundedPureExpr.Expr.IsPure]

theorem goodCountExpr_pure :
    BoundedPureExpr.Expr.IsPure (goodCountExpr s) := by
  simp [goodCountExpr, lowExpr, middleExpr,
    floorReferenceExpr, upperReferenceExpr,
    floorExpr, upperExpr, outdeg, k, r,
    BoundedPureExpr.Expr.IsPure]

theorem buyerCountExpr_evalB
    (σ : Env) (B h o : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hmax : BoundedPureExpr.Expr.pureMax (buyerCountExpr s) σ < B) :
    (buyerCountExpr s).evalB B σ =
      some (s.listedBuyersAt h o) := by
  have hp := buyerCountExpr_pure s
  have hvalue : BoundedPureExpr.Expr.pureValue (buyerCountExpr s) σ =
      s.listedBuyersAt h o := by
    have h₁ := BoundedPureExpr.Expr.eval_eq_pureValue
      (buyerCountExpr s) σ hp
    have h₂ := buyerCountExpr_eval s σ h o hh ho
    exact Option.some.inj (h₁.symm.trans h₂)
  simpa only [hvalue] using
    (BoundedPureExpr.Expr.evalB_of_pureMax_lt
      (buyerCountExpr s) σ B hp hmax)

theorem goodCountExpr_evalB
    (σ : Env) (B o : ℕ)
    (ho : σ.vars "market.outdeg" = o)
    (hmax : BoundedPureExpr.Expr.pureMax (goodCountExpr s) σ < B) :
    (goodCountExpr s).evalB B σ =
      some (s.listedGoodsAt o) := by
  have hp := goodCountExpr_pure s
  have hvalue : BoundedPureExpr.Expr.pureValue (goodCountExpr s) σ =
      s.listedGoodsAt o := by
    have h₁ := BoundedPureExpr.Expr.eval_eq_pureValue
      (goodCountExpr s) σ hp
    have h₂ := goodCountExpr_eval s σ o ho
    exact Option.some.inj (h₁.symm.trans h₂)
  simpa only [hvalue] using
    (BoundedPureExpr.Expr.evalB_of_pureMax_lt
      (goodCountExpr s) σ B hp hmax)

end MarketLocalCountExpr
end FairDivision.FE.Hardness
