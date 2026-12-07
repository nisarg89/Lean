import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedFullPolynomialDenBits
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedCoordinateDenCap

/-!
# Dimension-only numeric denominator cap for all selected FE QP coordinates

The selected rational potential and price coordinates have a polynomial
bit-length bound depending only on instance dimensions and common input bit
height. The exact KKT optimum has each positive-part auxiliary equal to
`max xi 0`, so the same power-of-two numeric denominator cap covers every
QP variable. The active pattern and weak-KKT column count do not occur in
the final cap. This is an output-size theorem, not a runtime theorem.

-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds

namespace FairDivision.FE

open FairDivision.Optimization

/-- One numeric denominator cap for every selected QP variable. Its
exponent is an explicit polynomial in agents, items, and input bit height. -/
def spernerQPKKTSelectedFullCoordinateDenCap (n m H : ℕ) : ℕ :=
  2 ^ spernerQPKKTSelectedFullPolynomialDenBitBudget n m H

/-- The selected real FE optimizer admits a rational KKT representative
whose potential, price, and positive-part denominators all meet the same
active-independent numeric cap. -/
theorem exists_selected_spernerQPKKT_full_coordinate_den_cap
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
      ∀ col : SpernerQPVar n m,
        (spernerQPVarValue y col).den ≤
          spernerQPKKTSelectedFullCoordinateDenCap n m H := by
  obtain ⟨y, cert, hselectedEq, hxi, hprice⟩ :=
    exists_selected_spernerQPKKT_short_denominators_full_polynomial
      v rho M₀ lam w y₀ cert₀ rows cols H hn hm hv hrho
      hMheight hlamHeight hw hM₀ hlam selected hselected
      hselectedOptimal
  refine ⟨y, cert, hselectedEq, ?_⟩
  intro col
  exact spernerQPKKT_all_coordinate_den_le_two_pow
    v rho M₀ lam w y cert hM₀ (le_of_lt hlam)
    (spernerQPKKTSelectedFullPolynomialDenBitBudget n m H)
    hxi hprice col

end FairDivision.FE
