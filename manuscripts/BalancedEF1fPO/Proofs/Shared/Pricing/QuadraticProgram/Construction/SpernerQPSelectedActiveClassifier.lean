import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedFullCoordinateDenCap
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPActiveResolutionParameters
import Mathlib.Tactic

/-!
# Input-derived exact active-row test for the FE selected-price QP

The mathematical output-size theorem supplies a common denominator cap for
all coordinates of the selected rational KKT point. The input-height bound
supplies the row-right-hand-side cap. A feasible rational point whose
objective gap is below the resulting rational resolution threshold then
identifies every exactly tight row by a direct rational slack comparison.
The production and running time of such an approximate point are separate.
-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds

namespace FairDivision.FE

open FairDivision.Optimization

/-- Coordinate accuracy used by the exact FE active-row test. -/
def spernerQPSelectedActiveResolutionEta (n m H : ℕ) : ℚ :=
  spernerQPActiveResolutionEta
    (spernerQPKKTSelectedFullCoordinateDenCap n m H)
    (4 * H ^ 6)

/-- A selected rational KKT point exists with an exact active-row test at
an entirely input-derived rational accuracy. For each sufficiently accurate
feasible approximation, the test compares only its literal row slacks. -/
theorem exists_selected_spernerQPKKT_with_active_classifier
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y₀ : SpernerRationalQPPoint n m)
    (cert₀ : SpernerRationalQPKKT v rho M₀ lam w y₀)
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hMheight : Height M₀ H)
    (hlamHeight : Height lam H) (hw : ∀ i, Height (w i) H)
    (hM₀ : 0 ≤ M₀) (hlam : 0 < lam)
    (selected : DualPoint n m)
    (hselected : selected ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ))
    (hselectedOptimal : ∀ z ∈ dualFeasibleBox
      (fun i g => (v i g : ℝ))
      (fun i => (spernerRationalWeight n rho w i : ℝ)) (M₀ : ℝ),
      regularizedDualObjective (lam : ℝ) selected ≤
        regularizedDualObjective (lam : ℝ) z) :
    ∃ y : SpernerRationalQPPoint n m,
      ∃ cert : SpernerRationalQPKKT v rho M₀ lam w y,
      ((fun i => (y.xi i : ℝ)), fun g => (y.price g : ℝ)) = selected ∧
      ∀ x : SpernerRationalQPPoint n m,
        SpernerRationalQPFeasible v
          (spernerRationalWeight n rho w) M₀ x →
        spernerRationalQPObjective lam x -
          spernerRationalQPObjective lam y <
          lam * (spernerQPSelectedActiveResolutionEta n m H) ^ 2 →
        SpernerRationalQPFeasible v
          (spernerRationalWeight n rho w) M₀
          (spernerQPPositivePart x) ∧
        ∀ row : SpernerQPRow n m,
          (spernerQPRowValue row y =
            (spernerQPRhs v rho M₀ row).eval w) ↔
          (spernerQPRowValue row (spernerQPPositivePart x) -
            (spernerQPRhs v rho M₀ row).eval w ≤
            ((1 : ℚ) /
              (((spernerQPKKTSelectedFullCoordinateDenCap n m H) ^ 2 *
                (4 * H ^ 6) : ℕ) : ℚ) ^ 2) / 2) := by
  obtain ⟨y, cert, hselectedEq, hcoord⟩ :=
    exists_selected_spernerQPKKT_full_coordinate_den_cap
      v rho M₀ lam w y₀ cert₀ rows cols H hn hm hv hrho
      hMheight hlamHeight hw hM₀ hlam selected hselected
      hselectedOptimal
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m H
  let C := 4 * H ^ 6
  let η := spernerQPSelectedActiveResolutionEta n m H
  have hD : 1 ≤ D := by
    dsimp [D, spernerQPKKTSelectedFullCoordinateDenCap]
    have hp : 0 < 2 ^ spernerQPKKTSelectedFullPolynomialDenBitBudget n m H :=
      pow_pos (by decide) _
    omega
  have hH : 1 ≤ H := by
    have hpos := rho.den_pos
    have hden := hrho.2
    omega
  have hC : 1 ≤ C := by
    dsimp [C]
    have hp : 0 < H ^ 6 := pow_pos (by omega) _
    omega
  have hη := spernerQPActiveResolutionEta_spec D C hD hC
  have hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C := by
    intro row
    exact spernerQPRhs_den_le_concrete_height
      v rho M₀ lam w H hn hm hv hrho hMheight hlamHeight hw row
  refine ⟨y, cert, hselectedEq, ?_⟩
  intro x hx hsmall
  exact cert.active_from_objective_gap
    v rho M₀ lam w y x hM₀ hlam D C hD hC
    (by intro col; exact hcoord col) hrhs
    η hη.1 hη.2 hx hsmall

end FairDivision.FE
