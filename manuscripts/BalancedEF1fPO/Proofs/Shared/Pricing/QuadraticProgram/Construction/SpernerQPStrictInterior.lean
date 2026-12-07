import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix

/-!
# A uniformly strict rational point for the FE selected-price QP

The selected-price program has a simple interior point once the positive-part
auxiliary coordinate is placed above the row potential. The previously defined
feasible midpoint uses equal values for those two coordinates and is therefore
not strict in the positive-above-row row. The point here uses one quarter,
one quarter, and one half of the box bound. Every literal matrix row has
rational slack at least one quarter when the box is 4V+1.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational point strictly inside every literal inequality of the
selected-price QP. -/
def spernerQPStrictPoint (n m : ℕ) (M₀ : ℚ) :
    SpernerRationalQPPoint n m :=
  ⟨(fun _ => M₀ / 4), (fun _ => M₀ / 4),
    (fun _ => M₀ / 2)⟩

/-- Uniform quarter-unit slack in all fixed and weighted QP rows. -/
theorem spernerQPStrictPoint_row_slack {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho : ℚ)
    (w : Fin n → ℚ) (V : ℚ) (hV : 0 ≤ V)
    (hweighted : ∀ i g,
      |spernerRationalWeight n rho w i * v i g| ≤ V)
    (row : SpernerQPRow n m) :
    (spernerQPRhs v rho (4 * V + 1) row).eval w + 1 / 4 ≤
      spernerQPRowValue row
        (spernerQPStrictPoint n m (4 * V + 1)) := by
  have hM : (1 : ℚ) ≤ 4 * V + 1 := by linarith
  cases row with
  | dual i g =>
      have hv := (abs_le.mp (hweighted i g)).2
      rw [spernerQPRhs_dual_eval]
      change spernerRationalWeight n rho w i * v i g + 1 / 4 ≤
        (4 * V + 1) / 4 + (4 * V + 1) / 4
      linarith
  | xiLower i =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | xiUpper i =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | priceLower g =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | priceUpper g =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | positiveLower i =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | positiveUpper i =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith
  | positiveAboveXi i =>
      simp only [spernerQPRhs, RationalAffine.eval_const,
        spernerQPRowValue, spernerQPStrictPoint]
      linarith

end FairDivision.FE
