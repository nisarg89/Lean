import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKT
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPDetectedTightMask

/-!
# Pad a selected FE KKT certificate at the detected Boolean mask

The manuscript's selected KKT certificate may list only rows carrying
nonzero multipliers. Extending it to all tight rows, then setting every
other multiplier to zero, gives a full-row witness whose mask is exactly
the computable rational slack test. This is the feasibility direction
needed for the fixed-size masked LP.

This source is staged for focused build and audit.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Lift a selected KKT witness to the full-row Boolean mask whenever
the detected set is exactly its tight-row set. -/
noncomputable def spernerQPPaddedKKT_of_detected_tight
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (D C : ℕ)
    (hdetected : spernerQPDetectedTightRows v rho M₀ w x D C =
      spernerQPTightRows v rho M₀ w y) :
    SpernerQPPaddedKKT v rho M₀ lam w y
      (fun row => spernerQPDetectedTightMask v rho M₀ w x D C
        ((spernerQPRowFinEquiv n m) row)) := by
  classical
  let certT := cert.with_all_tight_rows v rho M₀ lam w y
  let mask : SpernerQPRow n m → Bool :=
    fun row => spernerQPDetectedTightMask v rho M₀ w x D C
      ((spernerQPRowFinEquiv n m) row)
  have hactive : certT.active = spernerQPTightRows v rho M₀ w y := rfl
  have hmask (row : SpernerQPRow n m) :
      mask row = true ↔ row ∈ certT.active := by
    rw [hactive]
    simpa [mask, spernerQPTightRows] using
      (spernerQPDetectedTightMask_selected
        v rho M₀ w x y D C hdetected row)
  exact certT.toPadded mask hmask

/-- Sufficiently accurate rational QP output yields a full-row padded
KKT witness for the literal detected mask. -/
noncomputable def spernerQPPaddedKKT_of_objective_gap
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (η : ℚ) (hη : 0 < η)
    (hresolution : 4 * η <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hsmall : spernerRationalQPObjective lam x -
      spernerRationalQPObjective lam y < lam * η ^ 2) :
    SpernerQPPaddedKKT v rho M₀ lam w y
      (fun row => spernerQPDetectedTightMask v rho M₀ w x D C
        ((spernerQPRowFinEquiv n m) row)) := by
  have hdetected := spernerQPDetectedTightRows_eq_of_objective_gap
    v rho M₀ lam w y x cert hM₀ hlam D C hD hC
    hcoord hrhs η hη hresolution hx hsmall
  exact spernerQPPaddedKKT_of_detected_tight
    v rho M₀ lam w y x cert D C hdetected

end FairDivision.FE
