import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalFeasibilityFiniteVars
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# A rational weak-inequality encoding of finite active-row KKT

For a fixed active row set, primal feasibility, multiplier nonnegativity,
stationarity, and active-row tightness are all rational linear conditions
on the tagged tuple `(y, μ)`. Stationarity and tightness are encoded by
two weak inequalities. Thus the compiled rational-real feasibility
transfer applies to a real KKT point. This file defines the exact system;
its decoding and rational-lift theorems are separate.

This module and the focused rational KKT necessity audit compile with only standard Lean axioms.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Primal coordinates and active multipliers of a fixed KKT pattern. -/
abbrev FiniteKKTColumn (V R : Type*) (active : Finset R) :=
  V ⊕ active

/-- The five weak-row families of the rational KKT system. -/
inductive FiniteKKTRow (V R : Type*) (active : Finset R) where
  | primal : R → FiniteKKTRow V R active
  | multiplier : active → FiniteKKTRow V R active
  | stationarityLower : V → FiniteKKTRow V R active
  | stationarityUpper : V → FiniteKKTRow V R active
  | tightUpper : active → FiniteKKTRow V R active
  deriving Fintype, DecidableEq

/-- The query-independent rational coefficients of a fixed active KKT
system for `Ay ≥ b` and diagonal objective `½Qy²+cy`. -/
def finiteKKTMatrix
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (active : Finset R) :
    FiniteKKTRow V R active → FiniteKKTColumn V R active → ℚ
  | .primal r, .inl j => A r j
  | .primal _, .inr _ => 0
  | .multiplier _, .inl _ => 0
  | .multiplier a, .inr h => if a = h then 1 else 0
  | .stationarityLower j, .inl k => if j = k then -Q j else 0
  | .stationarityLower j, .inr a => A a.1 j
  | .stationarityUpper j, .inl k => if j = k then Q j else 0
  | .stationarityUpper j, .inr a => -A a.1 j
  | .tightUpper a, .inl j => -A a.1 j
  | .tightUpper _, .inr _ => 0

/-- Right-hand sides for the same weak system. -/
def finiteKKTRhs
    {V R : Type*} (c : V → ℚ) (b : R → ℚ)
    (active : Finset R) : FiniteKKTRow V R active → ℚ
  | .primal r => b r
  | .multiplier _ => 0
  | .stationarityLower j => c j
  | .stationarityUpper j => -c j
  | .tightUpper a => -b a.1

/-- Pack a primal tuple and active multipliers into the tagged columns. -/
def finiteKKTPoint
    {K V R : Type*} (active : Finset R)
    (y : V → K) (μ : active → K) :
    FiniteKKTColumn V R active → K
  | .inl j => y j
  | .inr a => μ a

/-- A coordinate expression for any packed weak-system row. -/
theorem finiteKKTMatrix_sum_primal
    {K V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    [CommRing K] (cast : ℚ →+* K)
    (Q : V → ℚ) (A : R → V → ℚ)
    (active : Finset R) (z : FiniteKKTColumn V R active → K)
    (r : R) :
    (∑ col : FiniteKKTColumn V R active,
      cast (finiteKKTMatrix Q A active (.primal r) col) * z col) =
      ∑ j : V, cast (A r j) * z (.inl j) := by
  simp [finiteKKTMatrix, Fintype.sum_sum_type,
        apply_ite]

/-- The real or rational KKT weak system, with the same rational matrix. -/
def FiniteKKTWeakSystem
    {K V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (cast : ℚ →+* K)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (active : Finset R) (z : FiniteKKTColumn V R active → K) : Prop :=
  ∀ row : FiniteKKTRow V R active,
    cast (finiteKKTRhs c b active row) ≤
      ∑ col : FiniteKKTColumn V R active,
        cast (finiteKKTMatrix Q A active row col) * z col


/-- The five weak row families decode exactly to feasible primal rows,
nonnegative active multipliers, stationarity, and tight active rows.
The theorem is field-generic so the same algebra is used over `ℚ` and `ℝ`. -/
theorem finiteKKTWeakSystem_iff
    {K V R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    (cast : ℚ →+* K)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (active : Finset R) (z : FiniteKKTColumn V R active → K) :
    FiniteKKTWeakSystem cast Q c A b active z ↔
      (∀ r : R, cast (b r) ≤
        ∑ j : V, cast (A r j) * z (.inl j)) ∧
      (∀ a : active, 0 ≤ z (.inr a)) ∧
      (∀ j : V, cast (Q j) * z (.inl j) + cast (c j) =
        ∑ a : active, cast (A a.1 j) * z (.inr a)) ∧
      (∀ a : active,
        (∑ j : V, cast (A a.1 j) * z (.inl j)) = cast (b a.1)) := by
  classical
  simp only [eq_ratCast] at *
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      simpa [FiniteKKTWeakSystem, finiteKKTRhs,
        finiteKKTMatrix, Fintype.sum_sum_type,
        apply_ite] using
        h (.primal r)
    · intro a
      simpa [FiniteKKTWeakSystem, finiteKKTRhs,
        finiteKKTMatrix, Fintype.sum_sum_type,
        apply_ite] using
        h (.multiplier a)
    · intro j
      have hlo := h (.stationarityLower j)
      have hhi := h (.stationarityUpper j)
      simp [finiteKKTRhs, finiteKKTMatrix,
        Fintype.sum_sum_type,
          apply_ite] at hlo hhi
      simp only [Finset.attach_eq_univ] at hlo hhi
      linarith
    · intro a
      have hlo := h (.primal a.1)
      have hhi := h (.tightUpper a)
      simp [finiteKKTRhs, finiteKKTMatrix,
        Fintype.sum_sum_type,
          apply_ite] at hlo hhi
      linarith
  · rintro ⟨hprimal, hmultiplier, hstation, htight⟩ row
    cases row with
    | primal r =>
        simpa [finiteKKTRhs, finiteKKTMatrix,
          Fintype.sum_sum_type,
          apply_ite] using hprimal r
    | multiplier a =>
        simpa [finiteKKTRhs, finiteKKTMatrix,
          Fintype.sum_sum_type,
          apply_ite] using hmultiplier a
    | stationarityLower j =>
        have h := hstation j
        simp [finiteKKTRhs, finiteKKTMatrix,
          Fintype.sum_sum_type,
          apply_ite]
        simp only [Finset.attach_eq_univ]
        linarith
    | stationarityUpper j =>
        have h := hstation j
        simp [finiteKKTRhs, finiteKKTMatrix,
          Fintype.sum_sum_type,
          apply_ite]
        simp only [Finset.attach_eq_univ]
        linarith
    | tightUpper a =>
        have h := htight a
        simp [finiteKKTRhs, finiteKKTMatrix,
          Fintype.sum_sum_type,
          apply_ite]
        linarith

end FairDivision.FE
