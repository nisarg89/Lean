import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix

/-!
# Real feasible competitors for the exact rational FE KKT certificate

The paper's rational QP certificate must rule out *real* competitors to
identify the continuous selected dual used by the topological argument.
This file embeds an arbitrary real boxed-dual competitor into the same
linearized `ξ,p,u` system, setting `u=(ξ)₊`. All rows and their coefficients
remain those fixed by the rational input instance.

The real competitor lift and its focused standard-axiom audit compile.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A real selected-dual point with its forced positive-part coordinates. -/
def spernerQPRealCandidate {n m : ℕ} (z : DualPoint n m) :
    SpernerQPVar n m → ℝ
  | .xi i => z.1 i
  | .price g => z.2 g
  | .positiveXi i => max (z.1 i) 0

/-- The literal real value of a QP constraint at a dual competitor. -/
def spernerQPRealRowValue {n m : ℕ}
    (row : SpernerQPRow n m) (z : DualPoint n m) : ℝ :=
  match row with
  | .dual i g => z.1 i + z.2 g
  | .xiLower i => z.1 i
  | .xiUpper i => -z.1 i
  | .priceLower g => z.2 g
  | .priceUpper g => -z.2 g
  | .positiveLower i => max (z.1 i) 0
  | .positiveUpper i => -max (z.1 i) 0
  | .positiveAboveXi i => max (z.1 i) 0 - z.1 i

/-- The literal row value is multiplication by the cast fixed matrix. -/
theorem spernerQPRealRowValue_eq_matrix {n m : ℕ}
    (row : SpernerQPRow n m) (z : DualPoint n m) :
    spernerQPRealRowValue row z =
      ∑ col : SpernerQPVar n m,
        (spernerQPRowCoefficient row col : ℝ) *
          spernerQPRealCandidate z col := by
  cases row <;>
    simp [spernerQPRealRowValue, spernerQPVar_sum,
      spernerQPRowCoefficient, spernerQPRealCandidate,
      apply_ite, mul_ite] <;> ring

/-- Every real boxed-dual point is feasible for all cast QP rows after
setting `uᵢ=max(ξᵢ,0)`. -/
theorem spernerQPRealCandidate_feasible {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (hM₀ : 0 ≤ M₀)
    (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ)) :
    ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w : ℝ) ≤
        spernerQPRealRowValue row z := by
  have hMreal : (0 : ℝ) ≤ M₀ := by exact_mod_cast hM₀
  intro row
  cases row with
  | dual i g =>
      simpa only [spernerQPRhs_dual_eval, Rat.cast_mul,
        spernerQPRealRowValue] using hz.2.2 i g
  | xiLower i =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealRowValue] using (abs_le.mp (hz.1 i)).1
  | xiUpper i =>
      have h := (abs_le.mp (hz.1 i)).2
      simp only [spernerQPRhs, RationalAffine.eval_const,
        Rat.cast_neg, spernerQPRealRowValue]
      linarith
  | priceLower g =>
      simpa [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealRowValue] using (abs_le.mp (hz.2.1 g)).1
  | priceUpper g =>
      have h := (abs_le.mp (hz.2.1 g)).2
      simp only [spernerQPRhs, RationalAffine.eval_const,
        Rat.cast_neg, spernerQPRealRowValue]
      linarith
  | positiveLower i =>
      simp [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealRowValue]
  | positiveUpper i =>
      have hxi := (abs_le.mp (hz.1 i)).2
      have hmax : max (z.1 i) 0 ≤ (M₀ : ℝ) :=
        max_le hxi hMreal
      simp only [spernerQPRhs, RationalAffine.eval_const,
        Rat.cast_neg, spernerQPRealRowValue]
      linarith
  | positiveAboveXi i =>
      simp [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRealRowValue]

/-- The cast diagonal objective on real candidates. -/
noncomputable def spernerQPRealMatrixObjective {n m : ℕ}
    (lam : ℚ) (z : DualPoint n m) : ℝ :=
  ∑ col : SpernerQPVar n m,
    ((spernerQPQuadratic lam col : ℝ) *
        (spernerQPRealCandidate z col)^2 / 2 +
      (spernerQPLinear col : ℝ) * spernerQPRealCandidate z col)

/-- The cast matrix objective is precisely the paper's real regularized
dual objective at every boxed competitor. -/
theorem spernerQPRealMatrixObjective_eq {n m : ℕ}
    (lam : ℚ) (z : DualPoint n m) :
    spernerQPRealMatrixObjective lam z =
      regularizedDualObjective (lam : ℝ) z := by
  have hxi : (∑ x : Fin n, (lam : ℝ) * z.1 x ^ 2) =
      (lam : ℝ) * ∑ x : Fin n, z.1 x ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun x : Fin n => z.1 x ^ 2) (lam : ℝ)).symm
  have hprice : (∑ x : Fin m, (lam : ℝ) * z.2 x ^ 2) =
      (lam : ℝ) * ∑ x : Fin m, z.2 x ^ 2 := by
    exact (Finset.mul_sum Finset.univ
      (fun x : Fin m => z.2 x ^ 2) (lam : ℝ)).symm
  simp [spernerQPRealMatrixObjective, spernerQPVar_sum,
    spernerQPQuadratic, spernerQPLinear,
    spernerQPRealCandidate, regularizedDualObjective,
    balancedDualObjective, dualQuadraticPenalty,
    Finset.sum_add_distrib]
  simp_rw [show ∀ a : ℝ, 2 * (lam : ℝ) * a ^ 2 / 2 =
    (lam : ℝ) * a ^ 2 by intro a; ring]
  rw [hxi, hprice]
  ring

end FairDivision.FE
