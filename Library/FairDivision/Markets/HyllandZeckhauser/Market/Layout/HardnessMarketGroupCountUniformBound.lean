import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketGroupCountExpr
import Mathlib.Tactic

/-!
# Uniform bounded-word evaluation of every market role count

Each group-count expression is literally a subtree of either the buyer
total or the listed-good total expression.  The existing finite
uniform bound therefore covers every intermediate word used by all
eleven role groups.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketGroupCountExpr

open Lax808846Proofs.Imp
open MarketLocalCountExpr BoundedPureExpr

/-- A syntactic subexpression relation for pure IMP+ arithmetic trees. -/
inductive Expr.IsSubexpr (sub : Expr) : Expr → Prop where
  | self : IsSubexpr sub sub
  | left {op : Bop} {a b : Expr} : IsSubexpr sub a → IsSubexpr sub (.bin op a b)
  | right {op : Bop} {a b : Expr} : IsSubexpr sub b → IsSubexpr sub (.bin op a b)

/-- The largest word of a subtree is no larger than the largest word
of its containing expression. -/
theorem Expr.pureMax_le_of_subexpr
    (sub whole : Expr) (σ : Env)
    (h : Expr.IsSubexpr sub whole) :
    BoundedPureExpr.Expr.pureMax sub σ ≤ BoundedPureExpr.Expr.pureMax whole σ := by
  induction h with
  | self => exact le_rfl
  | left _ ih =>
      exact ih.trans ((le_max_left _ _).trans (le_max_left _ _))
  | right _ ih =>
      exact ih.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- The buyer or good total containing a group as a subtree. -/
def Group.totalExpr (s : ThresholdMarketScale) :
    Group → Expr
  | .lower | .upper | .floor | .wire |
      .floorAnchor | .upperAnchor => buyerCountExpr s
  | .low | .middle | .high |
      .floorReference | .upperReference => goodCountExpr s

theorem Group.expr_subexpr_total
    (s : ThresholdMarketScale) (g : Group) :
    Expr.IsSubexpr (g.expr s) (g.totalExpr s) := by
  cases g with
  | lower => exact .left (.left (.left (.left (.left .self))))
  | upper => exact .left (.left (.left (.left (.right .self))))
  | floor => exact .left (.left (.left (.right .self)))
  | wire => exact .left (.left (.right .self))
  | floorAnchor => exact .left (.right .self)
  | upperAnchor => exact .right .self
  | low => exact .left (.left (.left (.left .self)))
  | middle => exact .left (.left (.left (.right .self)))
  | high => exact .left (.left (.right .self))
  | floorReference => exact .left (.right .self)
  | upperReference => exact .right .self

theorem Group.pureMax_le_total
    (s : ThresholdMarketScale) (g : Group)
    (σ : Env) :
    BoundedPureExpr.Expr.pureMax (g.expr s) σ ≤
      BoundedPureExpr.Expr.pureMax (g.totalExpr s) σ :=
  Expr.pureMax_le_of_subexpr _ _ σ
    (Group.expr_subexpr_total s g)

/-- The same fixed bound used for local total counts covers any role. -/
theorem Group.expr_uniformBound
    (s : ThresholdMarketScale) (g : Group)
    (σ : Env) (h o B : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    BoundedPureExpr.Expr.pureMax (g.expr s) σ < B := by
  apply (Group.pureMax_le_total s g σ).trans_lt
  have hBuyer := buyerCountExpr_uniformBound s σ h o B hh ho hh2 ho2 hB
  have hGood := goodCountExpr_uniformBound s σ h o B ho hh2 ho2 hB
  cases g <;> change _ < B
  · exact hBuyer
  · exact hBuyer
  · exact hBuyer
  · exact hBuyer
  · exact hBuyer
  · exact hBuyer
  · exact hGood
  · exact hGood
  · exact hGood
  · exact hGood
  · exact hGood

/-- Final bounded execution theorem for one of the eleven fixed group
arithmetic expressions. -/
theorem Group.expr_evalB_uniform
    (s : ThresholdMarketScale) (g : Group)
    (σ : Env) (h o B : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    (g.expr s).evalB B σ =
      some (g.count s h o) :=
  Group.expr_evalB s g σ B h o hh ho
    (Group.expr_uniformBound s g σ h o B
      hh ho hh2 ho2 hB)

end MarketGroupCountExpr
end FairDivision.FE.Hardness
