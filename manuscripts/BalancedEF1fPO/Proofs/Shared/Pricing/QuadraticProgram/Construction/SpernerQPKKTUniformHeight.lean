import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTAugmentedInteger
import Lax109476Proofs.RationalArithmeticBounds

/-!
# Uniform height of the finite FE KKT weak system

The finite KKT encoding introduces only signs, zero, and one around its four
numerical coefficient families. Consequently a common height bound for those
families is also a common height bound for the augmented matrix. The common
denominator then has at most the number of entries times the input bit height.
The concrete FE query bound is established separately.
-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds

namespace FairDivision.FE

/-- Taking the five weak-row families preserves a common rational height
bound. -/
theorem finiteKKTMatrix_height
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (active : Finset R)
    (B : ℕ) (hB : 1 ≤ B)
    (hQ : ∀ j, Height (Q j) B)
    (hA : ∀ r j, Height (A r j) B)
    (row : FiniteKKTRow V R active)
    (col : FiniteKKTColumn V R active) :
    Height (finiteKKTMatrix Q A active row col) B := by
  have hzero : Height (0 : ℚ) B :=
    height_mono 0 height_zero hB
  have hone : Height (1 : ℚ) B :=
    height_nat 1 B hB hB
  cases row with
  | primal r =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using hA r j
      | inr a => simpa [finiteKKTMatrix] using hzero
  | multiplier a =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using hzero
      | inr b =>
          by_cases hab : a = b
          · simpa [finiteKKTMatrix, hab] using hone
          · simpa [finiteKKTMatrix, hab] using hzero
  | stationarityLower j =>
      cases col with
      | inl k =>
          by_cases hjk : j = k
          · simpa [finiteKKTMatrix, hjk] using
              (height_neg (Q j) B (hQ j))
          · simpa [finiteKKTMatrix, hjk] using hzero
      | inr a => simpa [finiteKKTMatrix] using hA a.1 j
  | stationarityUpper j =>
      cases col with
      | inl k =>
          by_cases hjk : j = k
          · simpa [finiteKKTMatrix, hjk] using hQ j
          · simpa [finiteKKTMatrix, hjk] using hzero
      | inr a => simpa [finiteKKTMatrix] using
          (height_neg (A a.1 j) B (hA a.1 j))
  | tightUpper a =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using
          (height_neg (A a.1 j) B (hA a.1 j))
      | inr b => simpa [finiteKKTMatrix] using hzero

/-- The same height bound covers every weak-row right-hand side. -/
theorem finiteKKTRhs_height
    {V R : Type*} (c : V → ℚ) (b : R → ℚ)
    (active : Finset R) (B : ℕ) (hB : 1 ≤ B)
    (hc : ∀ j, Height (c j) B)
    (hb : ∀ r, Height (b r) B)
    (row : FiniteKKTRow V R active) :
    Height (finiteKKTRhs c b active row) B := by
  have hzero : Height (0 : ℚ) B :=
    height_mono 0 height_zero hB
  cases row with
  | primal r => simpa [finiteKKTRhs] using hb r
  | multiplier a => simpa [finiteKKTRhs] using hzero
  | stationarityLower j => simpa [finiteKKTRhs] using hc j
  | stationarityUpper j => simpa [finiteKKTRhs] using
      (height_neg (c j) B (hc j))
  | tightUpper a => simpa [finiteKKTRhs] using
      (height_neg (b a.1) B (hb a.1))

/-- Any four common input-height estimates bound the exact augmented KKT
matrix, uniformly over the unknown active pattern. -/
theorem spernerQPKKTAugmented_height_of_components
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (B : ℕ) (hB : 1 ≤ B)
    (hQ : ∀ j : SpernerQPVar n m, Height (spernerQPQuadratic lam j) B)
    (hA : ∀ r : SpernerQPRow n m, ∀ j : SpernerQPVar n m,
      Height (spernerQPRowCoefficient r j) B)
    (hc : ∀ j : SpernerQPVar n m, Height (spernerQPLinear j) B)
    (hb : ∀ r, Height ((spernerQPRhs v rho M₀ r).eval w) B)
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    Height (spernerQPKKTAugmented v rho M₀ lam w active row col) B := by
  cases col with
  | none =>
      simpa [spernerQPKKTAugmented] using
        finiteKKTRhs_height spernerQPLinear
          (fun r => (spernerQPRhs v rho M₀ r).eval w)
          active B hB hc hb row
  | some j =>
      simpa [spernerQPKKTAugmented] using
        finiteKKTMatrix_height
          (spernerQPQuadratic lam) spernerQPRowCoefficient
          active B hB hQ hA row j

/-- The matrix-denominator bit length is bounded by its number of entries
times one common rational-entry bit length. -/
theorem natSize_spernerQPKKTDen_le_of_uniform_height
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (B : ℕ)
    (hheight : ∀ row col,
      Height (spernerQPKKTAugmented v rho M₀ lam w active row col) B) :
    Nat.size (spernerQPKKTDen v rho M₀ lam w active) ≤
      1 + Fintype.card
        ((FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
         Option (FiniteKKTColumn (SpernerQPVar n m)
           (SpernerQPRow n m) active)) * Nat.size B := by
  let M := spernerQPKKTAugmented v rho M₀ lam w active
  have hden := natSize_spernerQPKKTDen_le
    v rho M₀ lam w active
  have hsum :
      (∑ p : (FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active),
        Nat.size ((M p.1 p.2).den)) ≤
      ∑ _p : (FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active), Nat.size B := by
    apply Finset.sum_le_sum
    intro p _
    exact Nat.size_le_size (hheight p.1 p.2).2
  calc
    Nat.size (spernerQPKKTDen v rho M₀ lam w active) ≤
        1 + ∑ p : (FiniteKKTRow (SpernerQPVar n m)
            (SpernerQPRow n m) active) ×
          Option (FiniteKKTColumn (SpernerQPVar n m)
            (SpernerQPRow n m) active),
          Nat.size ((M p.1 p.2).den) := by
            simpa only [M] using hden
    _ ≤ 1 + ∑ _p : (FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
        Option (FiniteKKTColumn (SpernerQPVar n m)
          (SpernerQPRow n m) active), Nat.size B :=
            Nat.add_le_add_left hsum 1
    _ = _ := by simp

end FairDivision.FE
