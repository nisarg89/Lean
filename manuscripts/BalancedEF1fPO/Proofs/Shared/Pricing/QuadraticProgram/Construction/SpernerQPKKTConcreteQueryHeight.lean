import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTUniformHeight
import Mathlib.Tactic

/-!
# Concrete input-height envelope for the FE QP KKT system

The only query-dependent primal row is the weighted singleton inequality.
A common rational height `H` for valuations, shift, QP radius,
regularization, and query weights, with both dimensions at most `H`, gives
height `4 * H^6` for every coefficient and right-hand side. The generic
finite KKT theorem then bounds the entire augmented matrix, independently
of the active pattern.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

/-- A height bound for one affine query weight. -/
theorem spernerRationalWeight_height {n : ℕ}
    (rho : ℚ) (w : Fin n → ℚ) (i : Fin n)
    (H : ℕ) (hH : 1 ≤ H) (hn : n ≤ H)
    (hrho : Height rho H) (hw : Height (w i) H) :
    Height (spernerRationalWeight n rho w i) (4 * H ^ 5) := by
  have hnat : Height (n : ℚ) H := height_nat n H hn hH
  have hone : Height (1 : ℚ) H := height_nat 1 H hH hH
  have hnrho : Height ((n : ℚ) * rho) (H * H) :=
    height_mul (n : ℚ) rho H H hnat hrho
  have hdiff : Height (1 - (n : ℚ) * rho)
      (2 * H * (H * H)) :=
    height_sub 1 ((n : ℚ) * rho) H (H * H) hone hnrho
  have hterm : Height ((1 - (n : ℚ) * rho) * w i)
      ((2 * H * (H * H)) * H) :=
    height_mul (1 - (n : ℚ) * rho) (w i)
      (2 * H * (H * H)) H hdiff hw
  have hsum : Height (rho + (1 - (n : ℚ) * rho) * w i)
      (2 * H * ((2 * H * (H * H)) * H)) :=
    height_add rho ((1 - (n : ℚ) * rho) * w i)
      H ((2 * H * (H * H)) * H) hrho hterm
  unfold spernerRationalWeight
  convert hsum using 1 <;> ring

/-- `4H^6` dominates the unit, the input height, and the `2H` diagonal
quadratic coefficient height when `H ≥ 1`. -/
theorem spernerQPKKTConcreteHeight_base (H : ℕ) (hH : 1 ≤ H) :
    1 ≤ 4 * H ^ 6 ∧ H ≤ 4 * H ^ 6 ∧ 2 * H ≤ 4 * H ^ 6 := by
  have hpow : H ≤ H ^ 6 := by
    calc
      H = H * 1 := by omega
      _ ≤ H * H ^ 5 := Nat.mul_le_mul_left H (Nat.one_le_pow 5 H (by omega))
      _ = H ^ 6 := by ring
  omega

/-- Every literal FE QP diagonal coefficient, fixed row coefficient,
linear coefficient, and query-evaluated RHS has one common height. -/
theorem spernerQPConcrete_components_height {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (H : ℕ)
    (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H) :
    let B := 4 * H ^ 6
    (∀ j : SpernerQPVar n m, Height (spernerQPQuadratic lam j) B) ∧
      (∀ r : SpernerQPRow n m, ∀ j : SpernerQPVar n m,
        Height (spernerQPRowCoefficient r j) B) ∧
      (∀ j, Height (spernerQPLinear (n := n) (m := m) j) B) ∧
      (∀ r, Height ((spernerQPRhs v rho M₀ r).eval w) B) := by
  let B := 4 * H ^ 6
  have hH : 1 ≤ H := by
    have hpos := rho.den_pos
    have hden := hrho.2
    omega
  obtain ⟨hB, hHB, htwoHB⟩ := spernerQPKKTConcreteHeight_base H hH
  have hzero : Height (0 : ℚ) B :=
    height_mono 0 height_zero hB
  have hone : Height (1 : ℚ) B := height_nat 1 B hB hB
  have htwo : Height (2 : ℚ) 2 :=
    height_nat 2 2 le_rfl (by omega)
  have h2lam : Height (2 * lam) B :=
    height_mono _ (height_mul (2 : ℚ) lam 2 H htwo hlam) htwoHB
  have hMh : Height M₀ B := height_mono _ hM₀ hHB
  have hminusM : Height (-M₀) B := height_neg M₀ B hMh
  have hQ : ∀ j : SpernerQPVar n m, Height (spernerQPQuadratic lam j) B := by
    intro j
    cases j with
    | xi i => simpa [spernerQPQuadratic] using h2lam
    | price g => simpa [spernerQPQuadratic] using h2lam
    | positiveXi i => simpa [spernerQPQuadratic] using hzero
  have hA : ∀ r : SpernerQPRow n m, ∀ j : SpernerQPVar n m,
      Height (spernerQPRowCoefficient r j) B := by
    intro r j
    have hentry : Height (spernerQPRowCoefficient r j) 1 := by
      cases r <;> cases j <;>
        simp [spernerQPRowCoefficient, Height] <;>
        split_ifs <;> norm_num
    exact height_mono _ hentry hB
  have hc : ∀ j, Height (spernerQPLinear (n := n) (m := m) j) B := by
    intro j
    have hquota : Height (((m / n : ℕ) : ℚ)) H :=
      height_nat (m / n) H
        ((Nat.div_le_self m n).trans hm) hH
    cases j with
    | xi i =>
        simpa [spernerQPLinear] using
          (height_mono _ hquota hHB)
    | price g => simpa [spernerQPLinear] using hone
    | positiveXi i => simpa [spernerQPLinear] using hone
  have hb : ∀ r, Height ((spernerQPRhs v rho M₀ r).eval w) B := by
    intro r
    cases r with
    | dual i g =>
        rw [spernerQPRhs_dual_eval]
        have hweight := spernerRationalWeight_height rho w i H hH hn hrho (hw i)
        have hdual := height_mul (spernerRationalWeight n rho w i)
          (v i g) (4 * H ^ 5) H hweight (hv i g)
        convert hdual using 1 <;> ring
    | xiLower i => simpa [spernerQPRhs, RationalAffine.eval_const] using hminusM
    | xiUpper i => simpa [spernerQPRhs, RationalAffine.eval_const] using hminusM
    | priceLower g => simpa [spernerQPRhs, RationalAffine.eval_const] using hminusM
    | priceUpper g => simpa [spernerQPRhs, RationalAffine.eval_const] using hminusM
    | positiveLower i => simpa [spernerQPRhs, RationalAffine.eval_const] using hzero
    | positiveUpper i => simpa [spernerQPRhs, RationalAffine.eval_const] using hminusM
    | positiveAboveXi i => simpa [spernerQPRhs, RationalAffine.eval_const] using hzero
  exact ⟨hQ, hA, hc, hb⟩

/-- The complete augmented FE KKT weak matrix has polynomial common
entry height for every active-set pattern. -/
theorem spernerQPKKTAugmented_concrete_height {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H)
    (row : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active)
    (col : Option (FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active)) :
    Height (spernerQPKKTAugmented v rho M₀ lam w active row col)
      (4 * H ^ 6) := by
  have hH : 1 ≤ H := by
    have hpos := rho.den_pos
    have hden := hrho.2
    omega
  have hcomponents := spernerQPConcrete_components_height
    v rho M₀ lam w H hn hm hv hrho hM₀ hlam hw
  exact spernerQPKKTAugmented_height_of_components
    v rho M₀ lam w active (4 * H ^ 6)
    (spernerQPKKTConcreteHeight_base H hH).1
    hcomponents.1 hcomponents.2.1 hcomponents.2.2.1
    hcomponents.2.2.2 row col

/-- Concrete bit bound for the denominator used to clear every augmented
KKT entry. Only the number of matrix entries remains as a finite cardinal. -/
theorem natSize_spernerQPKKTDen_le_concrete {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (active : Finset (SpernerQPRow n m))
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hM₀ : Height M₀ H)
    (hlam : Height lam H) (hw : ∀ i, Height (w i) H) :
    Nat.size (spernerQPKKTDen v rho M₀ lam w active) ≤
      1 + Fintype.card
        ((FiniteKKTRow (SpernerQPVar n m)
          (SpernerQPRow n m) active) ×
         Option (FiniteKKTColumn (SpernerQPVar n m)
           (SpernerQPRow n m) active)) *
        (4 + 6 * Nat.size H) := by
  have hsize : Nat.size (4 * H ^ 6) ≤ 4 + 6 * Nat.size H := by
    have hmul := size_mul_le 4 (H ^ 6)
    have hpow := size_pow_le H 6
    have hfour : Nat.size 4 = 3 := by decide
    omega
  have hden := natSize_spernerQPKKTDen_le_of_uniform_height
    v rho M₀ lam w active (4 * H ^ 6)
    (fun row col => spernerQPKKTAugmented_concrete_height
      v rho M₀ lam w active H hn hm hv hrho hM₀ hlam hw row col)
  have hmul := Nat.mul_le_mul_left
    (Fintype.card
      ((FiniteKKTRow (SpernerQPVar n m)
        (SpernerQPRow n m) active) ×
       Option (FiniteKKTColumn (SpernerQPVar n m)
         (SpernerQPRow n m) active))) hsize
  omega

end FairDivision.FE
