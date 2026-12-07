import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTEntryCountBound
import Mathlib.Tactic

/-!
# Active-independent denominator budget for the selected FE QP optimizer

The existing selected-optimizer output theorem has a denominator budget
expressed using the unknown active-set augmented-entry count. The finite
row/column cardinality bound replaces that count by one explicit polynomial
in agents and items. This is an output-size bound, not a runtime theorem.

-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds

namespace FairDivision.FE

open FairDivision.Optimization

/-- The denominator budget with the active augmented-entry count replaced
by its polynomial upper bound. The weak-KKT column count `c` is still the
exact count supplied to the reduced witness theorem. -/
def spernerQPKKTSelectedPolynomialDenBitBudget
    (n m c H : ℕ) : ℕ :=
  4 * (2 + (c + c) * ((c + c) +
    (1 + (spernerQPKKTEntryPolynomial n m + 1) *
      (4 + 6 * Nat.size H))))

/-- Replacing the active entry count by its polynomial bound can only
increase the denominator budget. -/
theorem spernerQPKKTSelectedDenBitBudget_le_polynomial {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) (c H : ℕ) :
    spernerQPKKTSelectedDenBitBudget active c H ≤
      spernerQPKKTSelectedPolynomialDenBitBudget n m c H := by
  let T := 4 + 6 * Nat.size H
  have hentry := spernerQPKKTEntryCount_le_polynomial active
  have hplus : spernerQPKKTEntryCount active + 1 ≤
      spernerQPKKTEntryPolynomial n m + 1 := by omega
  have hproduct := Nat.mul_le_mul_right T hplus
  have hplusOne := Nat.add_le_add_left hproduct 1
  have hplusColumns := Nat.add_le_add_left hplusOne (c + c)
  have hscaled := Nat.mul_le_mul_left (c + c) hplusColumns
  have hplusTwo := Nat.add_le_add_left hscaled 2
  have hfinal := Nat.mul_le_mul_left 4 hplusTwo
  simpa only [spernerQPKKTSelectedDenBitBudget,
    spernerQPKKTSelectedPolynomialDenBitBudget, T] using hfinal

/-- The selected real FE optimizer has a rational KKT representative whose
potential and price denominators meet an active-independent polynomial
budget. The initial rational certificate is used only for nonemptiness. -/
theorem exists_selected_spernerQPKKT_short_denominators_polynomial_entries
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
      (∀ i : Fin n, Nat.size (y.xi i).den ≤
        spernerQPKKTSelectedPolynomialDenBitBudget n m c H) ∧
      (∀ g : Fin m, Nat.size (y.price g).den ≤
        spernerQPKKTSelectedPolynomialDenBitBudget n m c H) := by
  obtain ⟨y, cert, hselectedEq, hxi, hprice⟩ :=
    exists_selected_spernerQPKKT_short_denominators_of_input_height
      v rho M₀ lam w y₀ cert₀ rows cols H hn hm hv hrho
      hMheight hlamHeight hw hM₀ hlam selected hselected
      hselectedOptimal
  have hbudget := spernerQPKKTSelectedDenBitBudget_le_polynomial
    cert₀.active c H
  exact ⟨y, cert, hselectedEq,
    (fun i => (hxi i).trans hbudget),
    (fun g => (hprice g).trans hbudget)⟩

end FairDivision.FE
