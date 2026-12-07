import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTSelectedConcreteDenBits
import Mathlib.Tactic

/-!
# One numeric denominator cap for all selected FE QP coordinates

The active-row classifier needs a denominator bound for potentials, prices,
and positive-part coordinates. The selected-KKT size theorem bounds the first
two. Exact optimality makes each positive-part coordinate `max xi 0`, so it
inherits the same numeric cap. This theorem does not search for the optimizer.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- A binary-length bound gives a power-of-two denominator cap. -/
theorem rat_den_le_two_pow_of_size_le
    (q : ℚ) (K : ℕ) (hK : Nat.size q.den ≤ K) :
    q.den ≤ 2 ^ K :=
  (Nat.lt_size_self q.den).le.trans
    (Nat.pow_le_pow_right (by decide) hK)

/-- At an exact KKT optimum, the positive-part coordinates have the same
numeric denominator cap as the potential coordinates. -/
theorem spernerQPKKT_all_coordinate_den_le_two_pow
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (cert : SpernerRationalQPKKT v rho M₀ lam w y)
    (hM₀ : 0 ≤ M₀) (hlam : 0 ≤ lam)
    (K : ℕ)
    (hxi : ∀ i : Fin n, Nat.size (y.xi i).den ≤ K)
    (hprice : ∀ g : Fin m, Nat.size (y.price g).den ≤ K)
    (col : SpernerQPVar n m) :
    (spernerQPVarValue y col).den ≤ 2 ^ K := by
  have hopt := SpernerRationalQPKKT.optimal_rational
    v rho M₀ lam w y hlam cert
  have hu (i : Fin n) : y.positiveXi i = max (y.xi i) 0 :=
    spernerRationalQPOptimum_positivePart v
      (spernerRationalWeight n rho w) M₀ lam hM₀ y hopt i
  cases col with
  | xi i =>
      simpa only [spernerQPVarValue] using
        rat_den_le_two_pow_of_size_le (y.xi i) K (hxi i)
  | price g =>
      simpa only [spernerQPVarValue] using
        rat_den_le_two_pow_of_size_le (y.price g) K (hprice g)
  | positiveXi i =>
      simp only [spernerQPVarValue, hu i]
      by_cases hnonneg : 0 ≤ y.xi i
      · rw [max_eq_left hnonneg]
        exact rat_den_le_two_pow_of_size_le (y.xi i) K (hxi i)
      · have hnonpos : y.xi i ≤ 0 :=
          (lt_of_not_ge hnonneg).le
        rw [max_eq_right hnonpos]
        simpa only [Rat.den_zero] using
          (Nat.one_le_pow K 2 (by decide))

/-- The input-height theorem now supplies the numeric cap consumed by the
exact active-row classifier, with no assumption on the active pattern. -/
theorem exists_selected_spernerQPKKT_with_coordinate_den_cap
    {n m r c : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y₀ : SpernerRationalQPPoint n m)
    (cert₀ : SpernerRationalQPKKT v rho M₀ lam w y₀)
    (rows : Fin r ≃ FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (cols : Fin c ≃ FiniteKKTColumn (SpernerQPVar n m)
      (SpernerQPRow n m) cert₀.active)
    (H : ℕ) (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Lax109476Proofs.RationalArithmeticBounds.Height (v i g) H)
    (hrho : Lax109476Proofs.RationalArithmeticBounds.Height rho H)
    (hMheight : Lax109476Proofs.RationalArithmeticBounds.Height M₀ H)
    (hlamHeight : Lax109476Proofs.RationalArithmeticBounds.Height lam H)
    (hw : ∀ i, Lax109476Proofs.RationalArithmeticBounds.Height (w i) H)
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
      (∀ col : SpernerQPVar n m,
        (spernerQPVarValue y col).den ≤
          2 ^ (spernerQPKKTSelectedDenBitBudget cert₀.active c H)) := by
  obtain ⟨y, cert, hselectedEq, hxi, hprice⟩ :=
    exists_selected_spernerQPKKT_short_denominators_of_input_height
      v rho M₀ lam w y₀ cert₀ rows cols H hn hm hv hrho
      hMheight hlamHeight hw hM₀ hlam selected
      hselected hselectedOptimal
  refine ⟨y, cert, hselectedEq, ?_⟩
  intro col
  exact spernerQPKKT_all_coordinate_den_le_two_pow
    v rho M₀ lam w y cert hM₀ (le_of_lt hlam)
    (spernerQPKKTSelectedDenBitBudget cert₀.active c H)
    hxi hprice col

end FairDivision.FE
