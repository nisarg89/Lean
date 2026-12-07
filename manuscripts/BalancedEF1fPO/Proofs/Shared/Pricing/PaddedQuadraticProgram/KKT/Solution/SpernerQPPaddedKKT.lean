import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import Mathlib.Tactic

/-!
# Fixed-size masked KKT certificate for the FE selected-price QP

One multiplier coordinate is reserved for every literal FE inequality.
The Boolean mask says which rows are treated as tight. An inactive
multiplier is zero, so the full stationarity sum is the usual sum over
active rows. This avoids any active-set-dependent row or column type in
the eventual costed LP encoder. The definitions below are exactly
equivalent to the existing manuscript KKT certificate at a matching
mask; no numerical assumption or new optimization result is introduced.

This is the compiled equivalence leaf for a fixed-size padded KKT LP.
The costed LP serialization is separate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.FE

/-- Full-row KKT data with a Boolean active mask. Inactive multipliers
vanish, while active rows are tight. -/
structure SpernerQPPaddedKKT {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (mask : SpernerQPRow n m → Bool) where
  multiplier : SpernerQPRow n m → ℚ
  feasible : SpernerQPMatrixFeasible v rho M₀ w y
  multiplier_nonneg : ∀ row, 0 ≤ multiplier row
  inactive_zero : ∀ row, mask row = false → multiplier row = 0
  tight : ∀ row, mask row = true →
    spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w
  stationary : ∀ col : SpernerQPVar n m,
    spernerQPQuadratic lam col * spernerQPVarValue y col +
      spernerQPLinear col =
        ∑ row : SpernerQPRow n m,
          multiplier row * spernerQPRowCoefficient row col

/-- The finite active set represented by a full-row Boolean mask. -/
def spernerQPPaddedActive {n m : ℕ}
    (mask : SpernerQPRow n m → Bool) :
    Finset (SpernerQPRow n m) := by
  classical
  exact Finset.univ.filter (fun row => mask row = true)

/-- Decoding a padded witness gives the original active-set KKT
certificate, with exactly the true mask entries active. -/
noncomputable def SpernerQPPaddedKKT.toCertificate
    {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho M₀ lam : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    {mask : SpernerQPRow n m → Bool}
    (padded : SpernerQPPaddedKKT v rho M₀ lam w y mask) :
    SpernerRationalQPKKT v rho M₀ lam w y := by
  classical
  let active := spernerQPPaddedActive mask
  have hactive (row : SpernerQPRow n m) :
      row ∈ active ↔ mask row = true := by
    simp [active, spernerQPPaddedActive]
  have hsum (col : SpernerQPVar n m) :
      (∑ row ∈ active,
          padded.multiplier row * spernerQPRowCoefficient row col) =
        ∑ row : SpernerQPRow n m,
          padded.multiplier row * spernerQPRowCoefficient row col := by
    apply Finset.sum_subset (Finset.subset_univ active)
    intro row _ hnot
    have hfalse : mask row = false := by
      cases hm : mask row with
      | false => rfl
      | true =>
          exact False.elim (hnot ((hactive row).mpr hm))
    simp [padded.inactive_zero row hfalse]
  refine {
    active := active
    multiplier := padded.multiplier
    feasible := padded.feasible
    multiplier_nonneg := ?_
    tight := ?_
    stationary := ?_
  }
  · intro row _
    exact padded.multiplier_nonneg row
  · intro row hrow
    exact padded.tight row ((hactive row).mp hrow)
  · intro col
    exact (padded.stationary col).trans (hsum col).symm

/-- A manuscript KKT certificate can be padded at any mask that marks
exactly its active rows. All other multiplier coordinates are set to zero. -/
noncomputable def SpernerRationalQPKKT.toPadded
    {n m : ℕ}
    {v : Fin n → Fin m → ℚ} {rho M₀ lam : ℚ}
    {w : Fin n → ℚ} {y : SpernerRationalQPPoint n m}
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (mask : SpernerQPRow n m → Bool)
    (hmask : ∀ row, mask row = true ↔ row ∈ cert.active) :
    SpernerQPPaddedKKT v rho M₀ lam w y mask := by
  classical
  let μ : SpernerQPRow n m → ℚ :=
    fun row => if h : row ∈ cert.active then cert.multiplier row else 0
  have hsum (col : SpernerQPVar n m) :
      (∑ row ∈ cert.active,
          cert.multiplier row * spernerQPRowCoefficient row col) =
        ∑ row : SpernerQPRow n m,
          μ row * spernerQPRowCoefficient row col := by
    calc
      _ = ∑ row ∈ cert.active,
          μ row * spernerQPRowCoefficient row col := by
            apply Finset.sum_congr rfl
            intro row hrow
            simp only [μ, dif_pos hrow]
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ cert.active)
        intro row _ hnot
        simp only [μ, dif_neg hnot, zero_mul]
  refine {
    multiplier := μ
    feasible := cert.feasible
    multiplier_nonneg := ?_
    inactive_zero := ?_
    tight := ?_
    stationary := ?_
  }
  · intro row
    by_cases hrow : row ∈ cert.active
    · simpa only [μ, dif_pos hrow] using
        cert.multiplier_nonneg row hrow
    · simp only [μ, dif_neg hrow]
      exact le_refl 0
  · intro row hfalse
    have hnot : row ∉ cert.active := by
      intro hrow
      have htrue := (hmask row).mpr hrow
      simp only [hfalse] at htrue
      cases htrue
    simp only [μ, dif_neg hnot]
  · intro row htrue
    exact cert.tight row ((hmask row).mp htrue)
  · intro col
    exact (cert.stationary col).trans (hsum col)

end FairDivision.FE
