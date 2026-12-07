import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.Existence
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Clearing rational input denominators

Mathlib's rational-matrix numerator and least-common-denominator machinery
provides the exact integer table used by Section 5's perturbation proof.
Multiplying every value by the same positive denominator preserves the final
EF[1,1] and constrained fPO properties. This module is a bridge for the
rational-input fixed-agent algorithm, not a new endpoint.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The common positive denominator of the binary-rational input table. -/
def rationalTableDen {n m : ℕ} (v : Fin n → Fin m → ℚ) : ℕ :=
  Matrix.den (v : Matrix (Fin n) (Fin m) ℚ)

/-- The integer table obtained by clearing all input denominators. -/
def rationalTableNum {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    Fin n → Fin m → ℤ :=
  Matrix.num (v : Matrix (Fin n) (Fin m) ℚ)

theorem rationalTableDen_pos {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    0 < rationalTableDen v := by
  exact Nat.pos_of_ne_zero (Matrix.den_ne_zero (v : Matrix (Fin n) (Fin m) ℚ))

/-- Each integerized entry is exactly the common denominator times the
original rational entry, after both are interpreted as reals. -/
theorem rationalTableNum_real_eq {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    (rationalTableNum v i g : ℝ) =
      (rationalTableDen v : ℝ) * (v i g : ℝ) := by
  let M : Matrix (Fin n) (Fin m) ℚ := v
  have hd : (M.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.den_ne_zero
  have hq : (M.num i g : ℚ) = (M.den : ℚ) * M i g := by
    have hmul : (M.num i g : ℚ) = M i g * (M.den : ℚ) :=
      (div_eq_iff hd).mp (Matrix.num_div_den M i g)
    simpa only [mul_comm] using hmul
  exact_mod_cast hq

/-- Integral bundle utility scales by the common positive denominator. -/
theorem rationalTableNum_additiveValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (B : Finset (Fin m)) :
    additiveValue (fun a g => (rationalTableNum v a g : ℝ)) i B =
      (rationalTableDen v : ℝ) *
        additiveValue (fun a g => (v a g : ℝ)) i B := by
  simp only [additiveValue]
  simp_rw [rationalTableNum_real_eq v i]
  rw [Finset.mul_sum]

/-- Fractional utility scales by the same denominator. -/
theorem rationalTableNum_fractionalValue {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (x : Fin n → Fin m → ℝ) (i : Fin n) :
    fractionalValue (fun a g => (rationalTableNum v a g : ℝ)) x i =
      (rationalTableDen v : ℝ) *
        fractionalValue (fun a g => (v a g : ℝ)) x i := by
  simp only [fractionalValue]
  simp_rw [rationalTableNum_real_eq v i]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  ring

/-- The paper's EF[1,1] property is invariant under clearing the common
positive denominator. -/
theorem rationalTableNum_ef11_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    IsEF11 (additiveAsBundleValue
      (fun i g => (rationalTableNum v i g : ℝ))) A ↔
    IsEF11 (additiveAsBundleValue
      (fun i g => (v i g : ℝ))) A := by
  have hD : (0 : ℝ) < rationalTableDen v := by
    exact_mod_cast rationalTableDen_pos v
  constructor
  · intro h i j
    obtain ⟨C, G, hC, hG, hineq⟩ := h i j
    refine ⟨C, G, hC, hG, ?_⟩
    dsimp [additiveAsBundleValue] at hineq ⊢
    rw [rationalTableNum_additiveValue, rationalTableNum_additiveValue] at hineq
    exact le_of_mul_le_mul_left hineq hD
  · intro h i j
    obtain ⟨C, G, hC, hG, hineq⟩ := h i j
    refine ⟨C, G, hC, hG, ?_⟩
    dsimp [additiveAsBundleValue] at hineq ⊢
    rw [rationalTableNum_additiveValue, rationalTableNum_additiveValue]
    exact mul_le_mul_of_nonneg_left hineq hD.le

/-- Constrained fractional Pareto optimality is invariant under clearing the
common positive denominator. -/
theorem rationalTableNum_constrainedFPO_iff {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    IsConstrainedFPO (fun i g => (rationalTableNum v i g : ℝ)) A ↔
      IsConstrainedFPO (fun i g => (v i g : ℝ)) A := by
  have hD : (0 : ℝ) < rationalTableDen v := by
    exact_mod_cast rationalTableDen_pos v
  constructor
  · intro h x hx ⟨hweak, i, hstrict⟩
    apply h x hx
    constructor
    · intro j
      rw [rationalTableNum_additiveValue, rationalTableNum_fractionalValue]
      exact mul_le_mul_of_nonneg_left (hweak j) hD.le
    · refine ⟨i, ?_⟩
      rw [rationalTableNum_additiveValue, rationalTableNum_fractionalValue]
      exact mul_lt_mul_of_pos_left hstrict hD
  · intro h x hx ⟨hweak, i, hstrict⟩
    apply h x hx
    constructor
    · intro j
      have hj := hweak j
      rw [rationalTableNum_additiveValue, rationalTableNum_fractionalValue] at hj
      exact le_of_mul_le_mul_left hj hD
    · refine ⟨i, ?_⟩
      have hi := hstrict
      rw [rationalTableNum_additiveValue, rationalTableNum_fractionalValue] at hi
      exact lt_of_mul_lt_mul_left hi hD.le


/-- A finite uniform integer singleton-value bound for the cleared table. -/
def rationalTableValueBound {n m : ℕ} (v : Fin n → Fin m → ℚ) : ℕ :=
  max 1 (Finset.univ.sup (fun p : Fin n × Fin m =>
    (rationalTableNum v p.1 p.2).natAbs))

theorem rationalTableValueBound_pos {n m : ℕ}
    (v : Fin n → Fin m → ℚ) :
    0 < rationalTableValueBound v := by
  simp [rationalTableValueBound]

/-- Every cleared value lies in the finite bound used by the integer
perturbation construction. -/
theorem rationalTableNum_abs_le_bound {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    |rationalTableNum v i g| ≤ (rationalTableValueBound v : ℤ) := by
  have hsup : (rationalTableNum v i g).natAbs ≤
      Finset.univ.sup (fun p : Fin n × Fin m =>
        (rationalTableNum v p.1 p.2).natAbs) := by
    exact Finset.le_sup (s := (Finset.univ : Finset (Fin n × Fin m)))
      (f := fun p : Fin n × Fin m =>
        (rationalTableNum v p.1 p.2).natAbs)
      (Finset.mem_univ (i, g))
  have hle : (rationalTableNum v i g).natAbs ≤
      rationalTableValueBound v :=
    hsup.trans (Nat.le_max_right _ _)
  have hcast : ((rationalTableNum v i g).natAbs : ℤ) ≤
      (rationalTableValueBound v : ℤ) := by exact_mod_cast hle
  simpa only [Int.natCast_natAbs] using hcast

end FairDivision.FE
