import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTNonnegativeLP
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedActiveClassifier

/-!
# Exact KKT feasibility for the detected tight-row set

The approximate-point classifier identifies every tight row of the selected
rational QP solution, while a KKT certificate may list only the rows with
nonzero multipliers. Zero multipliers extend that certificate to all tight
rows. Consequently the exact fixed-active-set LP remains feasible when its
active set is the one recovered by rational slack comparisons.

This is the mathematical recovery bridge. A costed LP call and its input
encoding are separate runtime obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.LinearProgram

/-- All literal QP inequalities tight at a rational point. -/
noncomputable def spernerQPTightRows {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m) :
    Finset (SpernerQPRow n m) := by
  classical
  exact Finset.univ.filter (fun row =>
    spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w)

/-- A KKT certificate can include every tight row by assigning zero
multipliers to the newly included rows. -/
noncomputable def SpernerRationalQPKKT.with_all_tight_rows
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y) :
    SpernerRationalQPKKT v rho M₀ lam w y := by
  classical
  let T := spernerQPTightRows v rho M₀ w y
  let μ : SpernerQPRow n m → ℚ :=
    fun row => if row ∈ cert.active then cert.multiplier row else 0
  have hsubset : cert.active ⊆ T := by
    intro row hrow
    simp only [T, spernerQPTightRows, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact cert.tight row hrow
  refine {
    active := T
    multiplier := μ
    feasible := cert.feasible
    multiplier_nonneg := ?_
    tight := ?_
    stationary := ?_
  }
  · intro row _
    by_cases hrow : row ∈ cert.active
    · simpa [μ, hrow] using cert.multiplier_nonneg row hrow
    · simp [μ, hrow]
  · intro row hrow
    simpa only [T, spernerQPTightRows, Finset.mem_filter,
      Finset.mem_univ, true_and] using hrow
  · intro col
    calc
      spernerQPQuadratic lam col * spernerQPVarValue y col +
          spernerQPLinear col =
        ∑ row ∈ cert.active,
          cert.multiplier row * spernerQPRowCoefficient row col :=
        cert.stationary col
      _ = ∑ row ∈ cert.active,
          μ row * spernerQPRowCoefficient row col := by
        apply Finset.sum_congr rfl
        intro row hrow
        simp [μ, hrow]
      _ = ∑ row ∈ T,
          μ row * spernerQPRowCoefficient row col := by
        apply Finset.sum_subset hsubset
        intro row _ hnot
        simp [μ, hnot]

/-- The same finite set is obtained from any row predicate proved
pointwise equivalent to exact tightness. -/
theorem spernerQPTightRows_eq_of_classifier
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (detected : Finset (SpernerQPRow n m))
    (hdetect : ∀ row : SpernerQPRow n m,
      row ∈ detected ↔
        spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w) :
    detected = spernerQPTightRows v rho M₀ w y := by
  classical
  ext row
  simpa only [spernerQPTightRows, Finset.mem_filter,
    Finset.mem_univ, true_and] using hdetect row

/-- A correctly detected tight-row set gives a feasible exact rational
KKT LP, even when the original certificate used a smaller active support. -/
theorem spernerQPKKTNonnegativeLP_feasible_of_detected_tight_rows
    {n m r s : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (detected : Finset (SpernerQPRow n m))
    (hdetect : ∀ row : SpernerQPRow n m,
      row ∈ detected ↔
        spernerQPRowValue row y = (spernerQPRhs v rho M₀ row).eval w)
    (rows : FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) detected ≃ Fin r)
    (vars : FiniteKKTSplitColumn (SpernerQPVar n m)
      (SpernerQPRow n m) detected ≃ Fin s) :
    ∃ x : Fin s → ℚ,
      PrimalFeasible
        (spernerQPKKTNonnegativeLP v rho M₀ lam w
          detected rows vars) x := by
  classical
  have hset := spernerQPTightRows_eq_of_classifier
    v rho M₀ w y detected hdetect
  subst detected
  let certT := cert.with_all_tight_rows v rho M₀ lam w y
  exact ⟨LaxFiniteLP.toFin vars
      (finiteKKTSplitPoint certT.active
        (finiteKKTPoint certT.active
          (spernerQPVarValue y)
          (fun a => certT.multiplier a.1))),
    spernerQPKKTNonnegativeLP_encode
      v rho M₀ lam w y certT rows vars⟩

end FairDivision.FE
