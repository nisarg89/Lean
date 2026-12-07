import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountUniformBound
import Mathlib.Tactic

/-!
# Eleven fixed market-group population expressions

The local total-count expressions already contain every buyer and good
group as a subtree.  The group writer uses these leaves individually
when it advances from one role block to the next.  This file keeps the
same arithmetic formulas as the manuscript and uses the shared pure
expression evaluator for bounded IMP+ semantics.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketGroupCountExpr

open Lax808846Proofs.Imp
open MarketLocalCountExpr BoundedPureExpr
open ThresholdMarketScale

inductive Group where
  | lower | upper | floor | wire | floorAnchor | upperAnchor
  | low | middle | high | floorReference | upperReference
  deriving DecidableEq

/-- The exact fixed arithmetic expression for each market role block. -/
def Group.expr (s : ThresholdMarketScale) : Group → Expr
  | .lower => lowerExpr s
  | .upper => upperExpr s
  | .floor => floorExpr s
  | .wire => wireExpr s
  | .floorAnchor => floorAnchorExpr s
  | .upperAnchor => upperAnchorExpr s
  | .low => lowExpr s
  | .middle => middleExpr s
  | .high => .lit 32
  | .floorReference => floorReferenceExpr s
  | .upperReference => upperReferenceExpr s

/-- The corresponding manuscript multiplicity at degree pair `(h,o)`. -/
def Group.count (s : ThresholdMarketScale)
    (h o : ℕ) : Group → ℕ
  | .lower => s.lowerLinks h
  | .upper => s.upperBuyers o
  | .floor => s.floorBuyers o
  | .wire => s.wireMultiplicity * o
  | .floorAnchor => s.floorAnchors o
  | .upperAnchor => s.upperAnchors o
  | .low => s.lowGoods o
  | .middle => s.middleGoods o
  | .high => s.highGoods
  | .floorReference => s.floorReferenceGoods o
  | .upperReference => s.upperReferenceGoods o

theorem Group.expr_pure (s : ThresholdMarketScale)
    (g : Group) : BoundedPureExpr.Expr.IsPure (g.expr s) := by
  cases g <;>
    simp [Group.expr, lowerExpr, upperExpr,
      floorExpr, wireExpr, floorAnchorExpr,
      upperAnchorExpr, lowExpr, middleExpr,
      floorReferenceExpr, upperReferenceExpr,
      MarketLocalCountExpr.indeg,
      MarketLocalCountExpr.outdeg,
      MarketLocalCountExpr.k,
      MarketLocalCountExpr.r,
      BoundedPureExpr.Expr.IsPure]

private theorem eval_add {σ : Env} {a b : Expr} {x y : ℕ}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Expr.add a b).eval σ = some (x + y) := by
  simp only [Expr.eval, ha, hb, Option.bind_some, Option.map_some, Bop.apply_add]

private theorem eval_sub {σ : Env} {a b : Expr} {x y : ℕ}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Expr.sub a b).eval σ = some (x - y) := by
  simp only [Expr.eval, ha, hb, Option.bind_some, Option.map_some, Bop.apply_sub]

private theorem eval_mul {σ : Env} {a b : Expr} {x y : ℕ}
    (ha : a.eval σ = some x) (hb : b.eval σ = some y) :
    (Expr.mul a b).eval σ = some (x * y) := by
  simp only [Expr.eval, ha, hb, Option.bind_some, Option.map_some, Bop.apply_mul]

theorem Group.expr_eval (s : ThresholdMarketScale)
    (g : Group) (σ : Env) (h o : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o) :
    (g.expr s).eval σ = some (g.count s h o) := by
  have hIn : indeg.eval σ = some h := congrArg some hh
  have hOut : outdeg.eval σ = some o := congrArg some ho
  have hUpper : (upperExpr s).eval σ = some (s.upperBuyers o) :=
    eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl
  have hFloor : (floorExpr s).eval σ = some (s.floorBuyers o) :=
    eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl
  cases g with
  | lower => exact eval_sub rfl (eval_mul rfl hIn)
  | upper => exact hUpper
  | floor => exact hFloor
  | wire => exact eval_mul (eval_mul rfl rfl) hOut
  | floorAnchor =>
      exact eval_mul (eval_mul (eval_add hFloor rfl) rfl) (eval_sub (eval_mul rfl rfl) rfl)
  | upperAnchor =>
      exact eval_mul (eval_mul (eval_add hUpper rfl) rfl) (eval_sub (eval_mul rfl rfl) rfl)
  | low => exact eval_add (eval_mul (eval_mul rfl rfl) hOut) rfl
  | middle => exact eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl
  | high => rfl
  | floorReference => exact eval_mul (eval_mul (eval_mul (eval_add hFloor rfl) rfl) rfl) rfl
  | upperReference => exact eval_mul (eval_mul (eval_mul (eval_add hUpper rfl) rfl) rfl) rfl

/-- One bound on all intermediate words certifies each group's exact
costed evaluation; there is no primitive arithmetic oracle. -/
theorem Group.expr_evalB (s : ThresholdMarketScale)
    (g : Group) (σ : Env) (B h o : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hmax : BoundedPureExpr.Expr.pureMax (g.expr s) σ < B) :
    (g.expr s).evalB B σ =
      some (g.count s h o) := by
  have hp := Group.expr_pure s g
  have hvalue : BoundedPureExpr.Expr.pureValue (g.expr s) σ =
      g.count s h o := by
    have h₁ := BoundedPureExpr.Expr.eval_eq_pureValue
      (g.expr s) σ hp
    have h₂ := Group.expr_eval s g σ h o hh ho
    exact Option.some.inj (h₁.symm.trans h₂)
  simpa only [hvalue] using
    (BoundedPureExpr.Expr.evalB_of_pureMax_lt
      (g.expr s) σ B hp hmax)

end MarketGroupCountExpr
end FairDivision.FE.Hardness
