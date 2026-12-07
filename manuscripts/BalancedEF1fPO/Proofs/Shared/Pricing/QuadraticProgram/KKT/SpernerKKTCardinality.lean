import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTLinearSystem
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

/-!
# Cardinality of a finite active-KKT weak system

The five weak-row families and the tagged primal/multiplier columns have
simple cardinal formulas. These are independent of the concrete FE QP and
of the particular active-row set.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Explicit sum code for the five weak-row families. -/
def finiteKKTRowSumEquiv (V R : Type*) (active : Finset R) :
    FiniteKKTRow V R active ≃
      R ⊕ (active ⊕ (V ⊕ (V ⊕ active))) where
  toFun
    | .primal r => .inl r
    | .multiplier a => .inr (.inl a)
    | .stationarityLower j => .inr (.inr (.inl j))
    | .stationarityUpper j => .inr (.inr (.inr (.inl j)))
    | .tightUpper a => .inr (.inr (.inr (.inr a)))
  invFun
    | .inl r => .primal r
    | .inr (.inl a) => .multiplier a
    | .inr (.inr (.inl j)) => .stationarityLower j
    | .inr (.inr (.inr (.inl j))) => .stationarityUpper j
    | .inr (.inr (.inr (.inr a))) => .tightUpper a
  left_inv := by
    intro row
    cases row <;> rfl
  right_inv := by
    intro code
    rcases code with r | code
    · rfl
    rcases code with a | code
    · rfl
    rcases code with j | code
    · rfl
    rcases code with j | a <;> rfl

/-- A weak KKT system has one primal row per inequality, two stationarity
rows per coordinate, and two rows per active multiplier. -/
theorem card_finiteKKTRow
    {V R : Type*} [Fintype V] [Fintype R]
    (active : Finset R) :
    Fintype.card (FiniteKKTRow V R active) =
      Fintype.card R + 2 * active.card + 2 * Fintype.card V := by
  classical
  calc
    Fintype.card (FiniteKKTRow V R active) =
        Fintype.card (R ⊕ (active ⊕ (V ⊕ (V ⊕ active)))) :=
      Fintype.card_congr (finiteKKTRowSumEquiv V R active)
    _ = Fintype.card R + 2 * active.card +
        2 * Fintype.card V := by
      simp only [Fintype.card_sum, Fintype.card_coe]
      omega

/-- KKT columns are the primal coordinates and active multipliers. -/
theorem card_finiteKKTColumn
    {V R : Type*} [Fintype V] [Fintype R]
    (active : Finset R) :
    Fintype.card (FiniteKKTColumn V R active) =
      Fintype.card V + active.card := by
  classical
  simp only [FiniteKKTColumn, Fintype.card_sum, Fintype.card_coe]

/-- Appending the right-hand side adds exactly one augmented column. -/
theorem card_option_finiteKKTColumn
    {V R : Type*} [Fintype V] [Fintype R]
    (active : Finset R) :
    Fintype.card (Option (FiniteKKTColumn V R active)) =
      1 + Fintype.card V + active.card := by
  classical
  rw [Fintype.card_option, card_finiteKKTColumn]
  omega

end FairDivision.FE
