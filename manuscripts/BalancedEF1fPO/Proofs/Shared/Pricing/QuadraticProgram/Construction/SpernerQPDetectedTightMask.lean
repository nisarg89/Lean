import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPDetectedTightLP
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteRows

/-!
# Computable FE active-row mask

The finite tight-row classifier has a literal Boolean representation in the
fixed manuscript-row order. This isolates the pure computation that a later
costed RAM loop must implement. It does not assert a runtime bound.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The exact rational slack comparison for one numbered QP row. -/
def spernerQPDetectedTightMask {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) (i : Fin (spernerQPRowCount n m)) : Bool :=
  let row := (spernerQPRowFinEquiv n m).symm i
  decide (spernerQPRowValue row (spernerQPPositivePart x) -
    (spernerQPRhs v rho M₀ row).eval w ≤
      ((1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2) / 2)

/-- The computable mask and the finite detected-row set agree row by row. -/
theorem spernerQPDetectedTightMask_correct {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x : SpernerRationalQPPoint n m)
    (D C : ℕ) (row : SpernerQPRow n m) :
    spernerQPDetectedTightMask v rho M₀ w x D C
      ((spernerQPRowFinEquiv n m) row) = true ↔
      row ∈ spernerQPDetectedTightRows v rho M₀ w x D C := by
  simp [spernerQPDetectedTightMask, spernerQPDetectedTightRows]

/-- Every selected tight row is exactly a true entry of the mask,
provided the objective-gap classifier has identified the selected set. -/
theorem spernerQPDetectedTightMask_selected {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (x y : SpernerRationalQPPoint n m)
    (D C : ℕ)
    (hdetected : spernerQPDetectedTightRows v rho M₀ w x D C =
      spernerQPTightRows v rho M₀ w y)
    (row : SpernerQPRow n m) :
    spernerQPDetectedTightMask v rho M₀ w x D C
      ((spernerQPRowFinEquiv n m) row) = true ↔
      spernerQPRowValue row y =
        (spernerQPRhs v rho M₀ row).eval w := by
  rw [spernerQPDetectedTightMask_correct, hdetected]
  simp [spernerQPTightRows]

end FairDivision.FE
