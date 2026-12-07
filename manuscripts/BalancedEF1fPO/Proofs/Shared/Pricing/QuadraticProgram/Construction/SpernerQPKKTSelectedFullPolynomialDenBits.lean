import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedPolynomialDenBits
import Mathlib.Tactic

/-!
# Dimension-only denominator budget for the selected FE QP optimizer

The reduced KKT witness column count is the number of primal coordinates
plus active multipliers. The active set has at most the fixed number of FE
QP inequalities. Substituting both cardinality bounds removes the last
active-set parameter from the selected optimizer's denominator budget.
This is an exact output-size theorem, not a runtime theorem.

-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds

namespace FairDivision.FE

open FairDivision.Optimization

/-- Every numbering of the KKT columns has at most the number of QP
variables plus the number of fixed QP rows. -/
theorem spernerQPKKTColumnCount_le {n m c : ℕ}
    (active : Finset (SpernerQPRow n m))
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) active) :
    c ≤ spernerQPVarCount n m + spernerQPRowCount n m := by
  classical
  have hcard := Fintype.card_congr cols
  have heq : c = spernerQPVarCount n m + active.card := by
    simpa only [Fintype.card_fin, card_finiteKKTColumn,
      card_spernerQPVar] using hcard
  have hactive := spernerQPActive_card_le_rowCount active
  omega

/-- The selected potential and price denominator budget using only the
fixed FE QP dimensions and the common input height. -/
def spernerQPKKTSelectedFullPolynomialDenBitBudget
    (n m H : ℕ) : ℕ :=
  spernerQPKKTSelectedPolynomialDenBitBudget n m
    (spernerQPVarCount n m + spernerQPRowCount n m) H

/-- Eliminating the exact weak-KKT column count increases the already
active-independent budget monotonically. -/
theorem spernerQPKKTSelectedPolynomialDenBitBudget_le_full
    (n m c H : ℕ)
    (hc : c ≤ spernerQPVarCount n m + spernerQPRowCount n m) :
    spernerQPKKTSelectedPolynomialDenBitBudget n m c H ≤
      spernerQPKKTSelectedFullPolynomialDenBitBudget n m H := by
  let C := spernerQPVarCount n m + spernerQPRowCount n m
  let K := 1 + (spernerQPKKTEntryPolynomial n m + 1) *
    (4 + 6 * Nat.size H)
  have htwice : c + c ≤ C + C := by omega
  have hinner : (c + c) + K ≤ (C + C) + K := by omega
  have hproduct := Nat.mul_le_mul htwice hinner
  have hplus := Nat.add_le_add_left hproduct 2
  have hfinal := Nat.mul_le_mul_left 4 hplus
  simpa only [spernerQPKKTSelectedPolynomialDenBitBudget,
    spernerQPKKTSelectedFullPolynomialDenBitBudget, C, K] using hfinal

/-- The selected real FE optimizer admits a rational KKT representative
whose potential and price denominators have a fixed polynomial bit budget
in the instance dimensions and common input bit height. -/
theorem exists_selected_spernerQPKKT_short_denominators_full_polynomial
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
        spernerQPKKTSelectedFullPolynomialDenBitBudget n m H) ∧
      (∀ g : Fin m, Nat.size (y.price g).den ≤
        spernerQPKKTSelectedFullPolynomialDenBitBudget n m H) := by
  obtain ⟨y, cert, hselectedEq, hxi, hprice⟩ :=
    exists_selected_spernerQPKKT_short_denominators_polynomial_entries
      v rho M₀ lam w y₀ cert₀ rows cols H hn hm hv hrho
      hMheight hlamHeight hw hM₀ hlam selected hselected
      hselectedOptimal
  have hcol := spernerQPKKTColumnCount_le cert₀.active cols
  have hbudget := spernerQPKKTSelectedPolynomialDenBitBudget_le_full
    n m c H hcol
  exact ⟨y, cert, hselectedEq,
    (fun i => (hxi i).trans hbudget),
    (fun g => (hprice g).trans hbudget)⟩

end FairDivision.FE
