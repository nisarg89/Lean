import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerKKTLinearSystem
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix

/-!
# Size envelopes for the FE selected-price QP KKT weak system

These are the coefficient bounds needed to apply the existing finite
weak-inequality Cramer witness machinery to an active KKT pattern. They
bound the mathematical rational rows; clearing their denominators and
transporting the Cramer output-length estimate are separate obligations.
No polynomial-time QP algorithm is claimed.


-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every literal primal QP row coefficient is zero, one, or minus one. -/
theorem spernerQPRowCoefficient_abs_le_one {n m : ℕ}
    (row : SpernerQPRow n m) (col : SpernerQPVar n m) :
    |spernerQPRowCoefficient row col| ≤ 1 := by
  cases row <;> cases col <;>
    simp [spernerQPRowCoefficient] <;>
    split_ifs <;> norm_num

/-- The KKT matrix introduces only primal coefficients and the diagonal
quadratic coefficient, with signs or unit multiplier entries. -/
theorem finiteKKTMatrix_abs_le
    {V R : Type*} [DecidableEq V] [DecidableEq R]
    (Q : V → ℚ) (A : R → V → ℚ) (active : Finset R)
    (BQ BA : ℚ)
    (hQ : ∀ j, |Q j| ≤ BQ)
    (hA : ∀ r j, |A r j| ≤ BA)
    (row : FiniteKKTRow V R active)
    (col : FiniteKKTColumn V R active) :
    |finiteKKTMatrix Q A active row col| ≤ max 1 (max BQ BA) := by
  have h0 : (0 : ℚ) ≤ max 1 (max BQ BA) :=
    le_trans (by norm_num : (0 : ℚ) ≤ 1) (le_max_left _ _)
  have h1 : (1 : ℚ) ≤ max 1 (max BQ BA) := le_max_left _ _
  have hQ' (j : V) : |Q j| ≤ max 1 (max BQ BA) :=
    (hQ j).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hA' (r : R) (j : V) : |A r j| ≤ max 1 (max BQ BA) :=
    (hA r j).trans ((le_max_right _ _).trans (le_max_right _ _))
  cases row with
  | primal r =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using hA' r j
      | inr a => simpa [finiteKKTMatrix] using h0
  | multiplier a =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using h0
      | inr h =>
          by_cases heq : a = h
          · simpa [finiteKKTMatrix, heq] using h1
          · simpa [finiteKKTMatrix, heq] using h0
  | stationarityLower j =>
      cases col with
      | inl k =>
          by_cases heq : j = k
          · simpa [finiteKKTMatrix, heq] using hQ' j
          · simpa [finiteKKTMatrix, heq] using h0
      | inr a => simpa [finiteKKTMatrix] using hA' a.1 j
  | stationarityUpper j =>
      cases col with
      | inl k =>
          by_cases heq : j = k
          · simpa [finiteKKTMatrix, heq] using hQ' j
          · simpa [finiteKKTMatrix, heq] using h0
      | inr a => simpa [finiteKKTMatrix] using hA' a.1 j
  | tightUpper a =>
      cases col with
      | inl j => simpa [finiteKKTMatrix] using hA' a.1 j
      | inr h => simpa [finiteKKTMatrix] using h0

/-- The concrete FE KKT matrix has a uniform rational magnitude envelope
set by the regularization coefficient. -/
theorem spernerQPKKTMatrix_abs_le {n m : ℕ}
    (lam : ℚ) (active : Finset (SpernerQPRow n m))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    |finiteKKTMatrix (spernerQPQuadratic lam)
      spernerQPRowCoefficient active row col| ≤
      max 1 (2 * |lam|) := by
  have hQ : ∀ j : SpernerQPVar n m,
      |spernerQPQuadratic lam j| ≤ 2 * |lam| := by
    intro j
    cases j <;> simp [spernerQPQuadratic, abs_mul]
  have h := finiteKKTMatrix_abs_le
    (spernerQPQuadratic lam) spernerQPRowCoefficient active
    (2 * |lam|) 1 hQ
    (fun r j => spernerQPRowCoefficient_abs_le_one r j)
    row col
  simpa [max_assoc, max_comm, max_left_comm] using h

/-- At a fixed rational query, every literal QP right-hand side is
bounded by the valuation and dual-radius envelope. -/
theorem spernerQPRhs_eval_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (V : ℚ)
    (hV : 0 ≤ V) (hM₀ : 0 ≤ M₀)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (row : SpernerQPRow n m) :
    |(spernerQPRhs v rho M₀ row).eval w| ≤ max V M₀ := by
  have hM : M₀ ≤ max V M₀ := le_max_right _ _
  have h0 : (0 : ℚ) ≤ max V M₀ := hV.trans (le_max_left _ _)
  cases row with
  | dual i g =>
      rw [spernerQPRhs_dual_eval]
      exact (hweighted i g).trans (le_max_left _ _)
  | xiLower i =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        abs_of_nonneg hM₀] using hM
  | xiUpper i =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        abs_of_nonneg hM₀] using hM
  | priceLower g =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        abs_of_nonneg hM₀] using hM
  | priceUpper g =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        abs_of_nonneg hM₀] using hM
  | positiveLower i =>
      simpa [spernerQPRhs, RationalAffine.eval_const] using h0
  | positiveUpper i =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        abs_of_nonneg hM₀] using hM
  | positiveAboveXi i =>
      simpa [spernerQPRhs, RationalAffine.eval_const] using h0

/-- The literal QP linear objective coefficients are the bundle
quota or one; their magnitude is bounded without reference to valuations. -/
theorem spernerQPLinear_abs_le {n m : ℕ}
    (col : SpernerQPVar n m) :
    |spernerQPLinear col| ≤ max (((m / n : ℕ) : ℚ)) 1 := by
  cases col with
  | xi i =>
      simpa [spernerQPLinear,
        abs_of_nonneg (show (0 : ℚ) ≤ (m / n : ℕ) by positivity)]
        using (le_max_left (((m / n : ℕ) : ℚ)) 1)
  | price g =>
      simpa [spernerQPLinear] using
        (le_max_right (((m / n : ℕ) : ℚ)) 1)
  | positiveXi i =>
      simpa [spernerQPLinear] using
        (le_max_right (((m / n : ℕ) : ℚ)) 1)

/-- Any fixed KKT weak right-hand side is bounded by the larger of the
primal-row and objective-linear bounds. -/
theorem finiteKKTRhs_abs_le
    {V R : Type*} (c : V → ℚ) (b : R → ℚ)
    (active : Finset R) (BC BB : ℚ)
    (hBC : 0 ≤ BC)
    (hc : ∀ j, |c j| ≤ BC)
    (hb : ∀ r, |b r| ≤ BB)
    (row : FiniteKKTRow V R active) :
    |finiteKKTRhs c b active row| ≤ max BC BB := by
  have h0 : (0 : ℚ) ≤ max BC BB :=
    hBC.trans (le_max_left _ _)
  cases row with
  | primal r =>
      simpa [finiteKKTRhs] using (hb r).trans (le_max_right _ _)
  | multiplier a =>
      simpa [finiteKKTRhs] using h0
  | stationarityLower j =>
      simpa [finiteKKTRhs] using (hc j).trans (le_max_left _ _)
  | stationarityUpper j =>
      simpa [finiteKKTRhs, abs_neg] using (hc j).trans (le_max_left _ _)
  | tightUpper a =>
      simpa [finiteKKTRhs, abs_neg] using (hb a.1).trans (le_max_right _ _)

/-- The literal FE active-KKT weak-row right-hand sides have one finite
bound in terms of the quota, weighted singleton values, and QP radius. -/
theorem spernerQPKKTRhs_abs_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (V : ℚ)
    (hV : 0 ≤ V) (hM₀ : 0 ≤ M₀)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (active : Finset (SpernerQPRow n m))
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    |finiteKKTRhs spernerQPLinear
      (fun r => (spernerQPRhs v rho M₀ r).eval w)
      active row| ≤
      max (max (((m / n : ℕ) : ℚ)) 1) (max V M₀) := by
  have hBC : (0 : ℚ) ≤ max (((m / n : ℕ) : ℚ)) 1 :=
    le_trans (by norm_num : (0 : ℚ) ≤ 1) (le_max_right _ _)
  exact finiteKKTRhs_abs_le
    spernerQPLinear
    (fun r => (spernerQPRhs v rho M₀ r).eval w)
    active (max (((m / n : ℕ) : ℚ)) 1) (max V M₀)
    hBC
    (fun j => spernerQPLinear_abs_le j)
    (fun r => spernerQPRhs_eval_abs_le v rho M₀ w V
      hV hM₀ hweighted r)
    row

end FairDivision.FE
