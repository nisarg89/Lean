import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerPaddedKKTLinearSystem
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LaxFiniteLPAdapter

/-!
# Fixed-size masked KKT system as a rational LP

Split every unrestricted primal and full-row multiplier coordinate into
positive and negative nonnegative coordinates. The zero-objective Lax
program has dimensions independent of the Boolean active-row mask.
The mathematical equivalence is exact; costed construction is separate.

This file is
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

open Lax109476.LinearProgram

abbrev PaddedKKTSplitColumn (V R : Type*) :=
  PaddedKKTColumn V R ⊕ PaddedKKTColumn V R

def paddedKKTSplitMatrix
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (mask : R → Bool) :
    PaddedKKTRow V R → PaddedKKTSplitColumn V R → ℚ
  | row, .inl col => paddedKKTMatrix Q A mask row col
  | row, .inr col => -paddedKKTMatrix Q A mask row col

def paddedKKTUnsplitPoint
    {V R : Type*} (u : PaddedKKTSplitColumn V R → ℚ) :
    PaddedKKTColumn V R → ℚ :=
  fun col => u (.inl col) - u (.inr col)

def paddedKKTSplitPoint
    {V R : Type*} (z : PaddedKKTColumn V R → ℚ) :
    PaddedKKTSplitColumn V R → ℚ
  | .inl col => max (z col) 0
  | .inr col => max (-z col) 0

theorem paddedKKTSplitMatrix_sum
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (mask : R → Bool)
    (u : PaddedKKTSplitColumn V R → ℚ)
    (row : PaddedKKTRow V R) :
    (∑ s : PaddedKKTSplitColumn V R,
      paddedKKTSplitMatrix Q A mask row s * u s) =
      ∑ col : PaddedKKTColumn V R,
        paddedKKTMatrix Q A mask row col *
          paddedKKTUnsplitPoint u col := by
  classical
  calc
    _ = (∑ col : PaddedKKTColumn V R,
          paddedKKTMatrix Q A mask row col * u (.inl col)) -
        (∑ col : PaddedKKTColumn V R,
          paddedKKTMatrix Q A mask row col * u (.inr col)) := by
      simp [paddedKKTSplitMatrix, Fintype.sum_sum_type,
        neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro col _
      simp only [paddedKKTUnsplitPoint]
      ring

theorem paddedKKTSplitPoint_nonneg
    {V R : Type*} (z : PaddedKKTColumn V R → ℚ) :
    ∀ s : PaddedKKTSplitColumn V R,
      0 ≤ paddedKKTSplitPoint z s := by
  intro s
  cases s <;> simp [paddedKKTSplitPoint]

theorem paddedKKTUnsplitPoint_split
    {V R : Type*} (z : PaddedKKTColumn V R → ℚ) :
    paddedKKTUnsplitPoint (paddedKKTSplitPoint z) = z := by
  funext col
  change max (z col) 0 - max (-z col) 0 = z col
  rcases le_total (z col) 0 with h | h
  · have hn : 0 ≤ -z col := neg_nonneg.mpr h
    rw [max_eq_right h, max_eq_left hn]
    ring
  · have hn : -z col ≤ 0 := neg_nonpos.mpr h
    rw [max_eq_left h, max_eq_right hn]
    ring

/-- Lax's maximization LP for the fixed-size masked weak system.
The objective is identically zero. -/
def paddedKKTNonnegativeLP
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (rows : PaddedKKTRow V R ≃ Fin r)
    (vars : PaddedKKTSplitColumn V R ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (mask : R → Bool) : Program ℚ r s :=
  LaxFiniteLP.toLaxProgram rows vars
    (paddedKKTSplitMatrix Q A mask)
    (paddedKKTRhs c b mask) (fun _ => 0)

theorem paddedKKTNonnegativeLP_feasible_iff
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (rows : PaddedKKTRow V R ≃ Fin r)
    (vars : PaddedKKTSplitColumn V R ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (mask : R → Bool) (u : PaddedKKTSplitColumn V R → ℚ) :
    PrimalFeasible
        (paddedKKTNonnegativeLP rows vars Q c A b mask)
        (LaxFiniteLP.toFin vars u) ↔
      (∀ j, 0 ≤ u j) ∧
        PaddedKKTWeakSystem Q c A b mask
          (paddedKKTUnsplitPoint u) := by
  classical
  change PrimalFeasible
      (LaxFiniteLP.toLaxProgram rows vars
        (paddedKKTSplitMatrix Q A mask)
        (paddedKKTRhs c b mask) (fun _ => 0))
      (LaxFiniteLP.toFin vars u) ↔ _
  rw [LaxFiniteLP.feasible_iff]
  constructor
  · rintro ⟨hnonneg, hrows⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    have h := hrows row
    rw [paddedKKTSplitMatrix_sum] at h
    simpa [PaddedKKTWeakSystem] using h
  · rintro ⟨hnonneg, hweak⟩
    refine ⟨hnonneg, ?_⟩
    intro row
    rw [paddedKKTSplitMatrix_sum]
    simpa [PaddedKKTWeakSystem] using hweak row

theorem paddedKKTNonnegativeLP_decode
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (rows : PaddedKKTRow V R ≃ Fin r)
    (vars : PaddedKKTSplitColumn V R ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (mask : R → Bool) (x : Fin s → ℚ)
    (hx : PrimalFeasible
      (paddedKKTNonnegativeLP rows vars Q c A b mask) x) :
    PaddedKKTWeakSystem Q c A b mask
      (paddedKKTUnsplitPoint (LaxFiniteLP.fromFin vars x)) := by
  have h :=
    (paddedKKTNonnegativeLP_feasible_iff rows vars Q c A b mask
      (LaxFiniteLP.fromFin vars x)).mp (by simpa using hx)
  exact h.2

theorem paddedKKTNonnegativeLP_encode
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (rows : PaddedKKTRow V R ≃ Fin r)
    (vars : PaddedKKTSplitColumn V R ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (mask : R → Bool) (z : PaddedKKTColumn V R → ℚ)
    (hz : PaddedKKTWeakSystem Q c A b mask z) :
    PrimalFeasible
      (paddedKKTNonnegativeLP rows vars Q c A b mask)
      (LaxFiniteLP.toFin vars (paddedKKTSplitPoint z)) := by
  apply (paddedKKTNonnegativeLP_feasible_iff rows vars Q c A b mask
    (paddedKKTSplitPoint z)).mpr
  refine ⟨paddedKKTSplitPoint_nonneg z, ?_⟩
  simpa only [paddedKKTUnsplitPoint_split] using hz

theorem paddedKKTNonnegativeLP_primalValue_zero
    {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R]
    {r s : ℕ}
    (rows : PaddedKKTRow V R ≃ Fin r)
    (vars : PaddedKKTSplitColumn V R ≃ Fin s)
    (Q c : V → ℚ) (A : R → V → ℚ) (b : R → ℚ)
    (mask : R → Bool) (x : Fin s → ℚ) :
    primalValue (paddedKKTNonnegativeLP rows vars Q c A b mask) x = 0 := by
  simp [primalValue, paddedKKTNonnegativeLP,
    LaxFiniteLP.toLaxProgram]

end FairDivision.FE
