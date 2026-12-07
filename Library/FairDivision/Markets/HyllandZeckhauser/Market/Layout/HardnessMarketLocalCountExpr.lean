import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketLocalWords
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Fixed IMP+ expressions for FE local market populations

The local block counts use only the incoming degree, outgoing degree,
and the fixed scale constants.  These expression trees contain no
array lookup or loop: the following identities compare their unbounded
IMP+ meaning directly with the manuscript's six buyer groups and five
good groups.  Bounded-word evaluation is a separate machine lemma.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalCountExpr

open Lax808846Proofs.Imp
open ThresholdMarketScale

variable (s : ThresholdMarketScale)

def indeg : Expr := .var "market.indeg"
def outdeg : Expr := .var "market.outdeg"
def k : Expr := .lit s.k
def r : Expr := .lit s.r

/-- The six buyer-group sizes as arithmetic expression trees. -/
def lowerExpr (_scale : ThresholdMarketScale) : Expr :=
  .sub (.lit 257) (.mul (.lit 3) indeg)

def upperExpr : Expr :=
  .sub (.mul (.mul (.lit 4) (k s)) outdeg)
    (.lit 256)

def floorExpr : Expr :=
  .sub (.mul (.mul (.lit 56) (k s)) outdeg)
    (.lit 127)

def wireExpr : Expr :=
  .mul (.mul (.lit 12) (k s)) outdeg

def floorAnchorExpr : Expr :=
  .mul
    (.mul (.add (floorExpr s) (.lit 1)) (r s))
    (.sub (.mul (.lit 160000) (k s)) (.lit 30000))

def upperAnchorExpr : Expr :=
  .mul
    (.mul (.add (upperExpr s) (.lit 1)) (r s))
    (.sub (.mul (.lit 160000) (k s)) (.lit 10000))

/-- One fixed expression for the buyer block size at a vertex. -/
def buyerCountExpr : Expr :=
  .add
    (.add
      (.add
        (.add
          (.add (lowerExpr s) (upperExpr s))
          (floorExpr s))
        (wireExpr s))
      (floorAnchorExpr s))
    (upperAnchorExpr s)

/-- The five listed-good group sizes. -/
def lowExpr : Expr :=
  .add (.mul (.mul (.lit 12) (k s)) outdeg)
    (.lit 64)

def middleExpr : Expr :=
  .sub (.mul (.mul (.lit 2) (k s)) outdeg)
    (.lit 96)

def floorReferenceExpr : Expr :=
  .mul
    (.mul (.mul (.add (floorExpr s) (.lit 1))
        (.lit 80000)) (k s))
    (r s)

def upperReferenceExpr : Expr :=
  .mul
    (.mul (.mul (.add (upperExpr s) (.lit 1))
        (.lit 80000)) (k s))
    (r s)

/-- One fixed expression for the listed-good block size. -/
def goodCountExpr : Expr :=
  .add
    (.add
      (.add
        (.add (lowExpr s) (middleExpr s))
        (.lit 32))
      (floorReferenceExpr s))
    (upperReferenceExpr s)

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

private theorem upper_eval (σ : Env) (o : ℕ) (ho : σ.vars "market.outdeg" = o) :
    (upperExpr s).eval σ = some (s.upperBuyers o) := by
  have hOut : outdeg.eval σ = some o := congrArg some ho
  exact eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl

private theorem floor_eval (σ : Env) (o : ℕ) (ho : σ.vars "market.outdeg" = o) :
    (floorExpr s).eval σ = some (s.floorBuyers o) := by
  have hOut : outdeg.eval σ = some o := congrArg some ho
  exact eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl

/-- The unbounded IMP+ expression computes the exact manuscript buyer
population for the degree words in its two registers. -/
theorem buyerCountExpr_eval
    (σ : Env) (h o : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o) :
    (buyerCountExpr s).eval σ =
      some (s.listedBuyersAt h o) := by
  have hIn : indeg.eval σ = some h := congrArg some hh
  have hOut : outdeg.eval σ = some o := congrArg some ho
  have hLower : (lowerExpr s).eval σ = some (s.lowerLinks h) :=
    eval_sub rfl (eval_mul rfl hIn)
  have hUpper := upper_eval s σ o ho
  have hFloor := floor_eval s σ o ho
  have hWire : (wireExpr s).eval σ = some (s.wireMultiplicity * o) :=
    eval_mul (eval_mul rfl rfl) hOut
  have hFloorAnchor : (floorAnchorExpr s).eval σ = some (s.floorAnchors o) :=
    eval_mul (eval_mul (eval_add hFloor rfl) rfl) (eval_sub (eval_mul rfl rfl) rfl)
  have hUpperAnchor : (upperAnchorExpr s).eval σ = some (s.upperAnchors o) :=
    eval_mul (eval_mul (eval_add hUpper rfl) rfl) (eval_sub (eval_mul rfl rfl) rfl)
  exact eval_add (eval_add (eval_add (eval_add (eval_add hLower hUpper) hFloor)
    hWire) hFloorAnchor) hUpperAnchor

/-- The analogous expression computes the exact manuscript listed-good
population. -/
theorem goodCountExpr_eval
    (σ : Env) (o : ℕ)
    (ho : σ.vars "market.outdeg" = o) :
    (goodCountExpr s).eval σ =
      some (s.listedGoodsAt o) := by
  have hOut : outdeg.eval σ = some o := congrArg some ho
  have hLow : (lowExpr s).eval σ = some (s.lowGoods o) :=
    eval_add (eval_mul (eval_mul rfl rfl) hOut) rfl
  have hMiddle : (middleExpr s).eval σ = some (s.middleGoods o) :=
    eval_sub (eval_mul (eval_mul rfl rfl) hOut) rfl
  have hFloor := floor_eval s σ o ho
  have hUpper := upper_eval s σ o ho
  have hFloorReference : (floorReferenceExpr s).eval σ = some (s.floorReferenceGoods o) :=
    eval_mul (eval_mul (eval_mul (eval_add hFloor rfl) rfl) rfl) rfl
  have hUpperReference : (upperReferenceExpr s).eval σ = some (s.upperReferenceGoods o) :=
    eval_mul (eval_mul (eval_mul (eval_add hUpper rfl) rfl) rfl) rfl
  exact eval_add (eval_add (eval_add (eval_add hLow hMiddle) rfl) hFloorReference) hUpperReference

end MarketLocalCountExpr
end FairDivision.FE.Hardness
