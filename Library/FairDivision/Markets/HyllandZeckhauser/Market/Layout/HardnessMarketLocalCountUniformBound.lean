import FairDivision.Markets.HyllandZeckhauser.Market.Layout.HardnessMarketLocalCountBounded
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniform word bound for FE local market arithmetic

Admissible source degrees lie in `{0,1,2}`.  The largest intermediate
word in either fixed local-count expression can therefore be bounded
by a single finite maximum depending only on the fixed market scale.
The bound is independent of the graph size.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketLocalCountExpr

open Lax808846Proofs.Imp
open BoundedPureExpr

/-- A canonical environment for one incoming and outgoing degree pair. -/
def degreeEnv (h o : ℕ) : Env :=
  { vars := fun x =>
      if x = "market.indeg" then h
      else if x = "market.outdeg" then o
      else 0
    arrs := fun _ => []
    inp := []
    out := [] }

/-- Largest intermediate across both local-count expressions at one
pair of degree words. -/
def countMax (s : ThresholdMarketScale) (h o : ℕ) : ℕ :=
  max (BoundedPureExpr.Expr.pureMax (buyerCountExpr s) (degreeEnv h o))
    (BoundedPureExpr.Expr.pureMax (goodCountExpr s) (degreeEnv h o))

/-- A fixed constant covering all degree pairs allowed by the source
promise.  The extra one makes every intermediate strictly below it. -/
def uniformCountBound (s : ThresholdMarketScale) : ℕ :=
  1 + ∑ h ∈ Finset.range 3,
    ∑ o ∈ Finset.range 3, countMax s h o

theorem countMax_lt_uniform
    (s : ThresholdMarketScale) (h o : ℕ)
    (hh : h ≤ 2) (ho : o ≤ 2) :
    countMax s h o < uniformCountBound s := by
  have hmem : h ∈ Finset.range 3 := by
    simp only [Finset.mem_range]
    omega
  have omem : o ∈ Finset.range 3 := by
    simp only [Finset.mem_range]
    omega
  have hinner : countMax s h o ≤
      ∑ j ∈ Finset.range 3, countMax s h j :=
    Finset.single_le_sum
      (fun j _ => Nat.zero_le (countMax s h j)) omem
  have houter :
      (∑ j ∈ Finset.range 3, countMax s h j) ≤
      ∑ i ∈ Finset.range 3,
        ∑ j ∈ Finset.range 3, countMax s i j :=
    Finset.single_le_sum
      (fun i _ => Nat.zero_le
        (∑ j ∈ Finset.range 3, countMax s i j)) hmem
  unfold uniformCountBound
  omega

/-- Registers read by the value and intermediate-word interpretations. -/
private def scalarReads : Expr → List String
  | .lit _ | .get _ _ => []
  | .var x => [x]
  | .bin _ a b => scalarReads a ++ scalarReads b

private theorem pureEnvironmentCongr (e : Expr) (σ τ : Env)
    (h : ∀ x ∈ scalarReads e, σ.vars x = τ.vars x) :
    BoundedPureExpr.Expr.pureValue e σ = BoundedPureExpr.Expr.pureValue e τ ∧
      BoundedPureExpr.Expr.pureMax e σ = BoundedPureExpr.Expr.pureMax e τ := by
  induction e with
  | lit n => exact ⟨rfl, rfl⟩
  | var x => exact ⟨h x (by simp [scalarReads]), h x (by simp [scalarReads])⟩
  | get a i => exact ⟨rfl, rfl⟩
  | bin op a b iha ihb =>
      have ha := iha (fun x hx => h x (by simp [scalarReads, hx]))
      have hb := ihb (fun x hx => h x (by simp [scalarReads, hx]))
      simp only [BoundedPureExpr.Expr.pureValue, BoundedPureExpr.Expr.pureMax,
        ha.1, ha.2, hb.1, hb.2, eq_self_iff_true, and_self]

theorem buyerCountExpr_pureMax_degreeEnv
    (s : ThresholdMarketScale) (σ : Env) (h o : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o) :
    BoundedPureExpr.Expr.pureMax (buyerCountExpr s) σ =
      BoundedPureExpr.Expr.pureMax (buyerCountExpr s) (degreeEnv h o) := by
  refine (pureEnvironmentCongr (buyerCountExpr s) σ (degreeEnv h o) ?_).2
  intro x hx
  simp [buyerCountExpr, lowerExpr, upperExpr,
    floorExpr, wireExpr, floorAnchorExpr,
    upperAnchorExpr, indeg, outdeg, k, r, scalarReads] at hx
  rcases hx with rfl | rfl <;> simp [degreeEnv, hh, ho]

theorem goodCountExpr_pureMax_degreeEnv
    (s : ThresholdMarketScale) (σ : Env) (h o : ℕ)
    (ho : σ.vars "market.outdeg" = o) :
    BoundedPureExpr.Expr.pureMax (goodCountExpr s) σ =
      BoundedPureExpr.Expr.pureMax (goodCountExpr s) (degreeEnv h o) := by
  refine (pureEnvironmentCongr (goodCountExpr s) σ (degreeEnv h o) ?_).2
  intro x hx
  simp [goodCountExpr, lowExpr, middleExpr,
    floorReferenceExpr, upperReferenceExpr,
    floorExpr, upperExpr, outdeg, k, r, scalarReads] at hx
  subst x
  simp [degreeEnv, ho]

theorem buyerCountExpr_uniformBound
    (s : ThresholdMarketScale) (σ : Env)
    (h o B : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    BoundedPureExpr.Expr.pureMax (buyerCountExpr s) σ < B := by
  rw [buyerCountExpr_pureMax_degreeEnv s σ h o hh ho]
  exact (le_max_left _ _).trans_lt
    ((countMax_lt_uniform s h o hh2 ho2).trans_le hB)

theorem goodCountExpr_uniformBound
    (s : ThresholdMarketScale) (σ : Env)
    (h o B : ℕ)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    BoundedPureExpr.Expr.pureMax (goodCountExpr s) σ < B := by
  rw [goodCountExpr_pureMax_degreeEnv s σ h o ho]
  exact (le_max_right _ _).trans_lt
    ((countMax_lt_uniform s h o hh2 ho2).trans_le hB)

end MarketLocalCountExpr
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness.MarketLocalCountExpr

open Lax808846Proofs.Imp
open BoundedPureExpr

/-- The final buyer population itself fits once every intermediate
expression word fits. -/
theorem buyerCount_lt_bound
    (s : ThresholdMarketScale) (σ : Env)
    (h o B : ℕ)
    (hh : σ.vars "market.indeg" = h)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    s.listedBuyersAt h o < B := by
  have hp := buyerCountExpr_pure s
  have hvalue : BoundedPureExpr.Expr.pureValue (buyerCountExpr s) σ =
      s.listedBuyersAt h o := by
    have h₁ := BoundedPureExpr.Expr.eval_eq_pureValue
      (buyerCountExpr s) σ hp
    have h₂ := buyerCountExpr_eval s σ h o hh ho
    exact Option.some.inj (h₁.symm.trans h₂)
  rw [← hvalue]
  exact (BoundedPureExpr.Expr.pureValue_le_pureMax
    (buyerCountExpr s) σ).trans_lt
      (buyerCountExpr_uniformBound
        s σ h o B hh ho hh2 ho2 hB)

/-- The final listed-good population fits the same fixed bound. -/
theorem goodCount_lt_bound
    (s : ThresholdMarketScale) (σ : Env)
    (h o B : ℕ)
    (ho : σ.vars "market.outdeg" = o)
    (hh2 : h ≤ 2) (ho2 : o ≤ 2)
    (hB : uniformCountBound s ≤ B) :
    s.listedGoodsAt o < B := by
  have hp := goodCountExpr_pure s
  have hvalue : BoundedPureExpr.Expr.pureValue (goodCountExpr s) σ =
      s.listedGoodsAt o := by
    have h₁ := BoundedPureExpr.Expr.eval_eq_pureValue
      (goodCountExpr s) σ hp
    have h₂ := goodCountExpr_eval s σ o ho
    exact Option.some.inj (h₁.symm.trans h₂)
  rw [← hvalue]
  exact (BoundedPureExpr.Expr.pureValue_le_pureMax
    (goodCountExpr s) σ).trans_lt
      (goodCountExpr_uniformBound
        s σ h o B ho hh2 ho2 hB)

end FairDivision.FE.Hardness.MarketLocalCountExpr
