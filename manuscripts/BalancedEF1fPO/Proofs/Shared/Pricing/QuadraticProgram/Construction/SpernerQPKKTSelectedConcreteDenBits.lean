import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteScaledIntegerHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTReducedSelectedOptimizerBits
import Mathlib.Tactic

/-!
# Input-derived denominators for the selected FE QP optimizer

The reduced weak-KKT witness already yields short rational coordinates once
an integerized entry bound is supplied. The concrete query-height estimate
supplies that bound for every active pattern, and strict convexity identifies
the resulting rational potential and price coordinates with the selected
real optimizer. This is a mathematical output-size theorem; it makes no
claim about the running time of the search algorithm.
-/

set_option autoImplicit false

open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

namespace FairDivision.FE

open FairDivision.Optimization

/-- Number of augmented KKT rational entries for one active-row set. -/
def spernerQPKKTEntryCount {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) : ℕ :=
  Fintype.card
    ((FiniteKKTRow (SpernerQPVar n m)
      (SpernerQPRow n m) active) ×
     Option (FiniteKKTColumn (SpernerQPVar n m)
       (SpernerQPRow n m) active))

/-- A uniform binary denominator budget for the selected potential and
price coordinates, given `c` weak-KKT columns and common input height `H`. -/
def spernerQPKKTSelectedDenBitBudget {n m : ℕ}
    (active : Finset (SpernerQPRow n m)) (c H : ℕ) : ℕ :=
  4 * (2 + (c + c) * ((c + c) +
    (1 + (spernerQPKKTEntryCount active + 1) *
      (4 + 6 * Nat.size H))))

/-- The unknown exact active set admits a rational KKT representative whose
selected potential and price denominators have an explicit input-derived
binary length. The initial certificate establishes KKT feasibility only. -/
theorem exists_selected_spernerQPKKT_short_denominators_of_input_height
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
        spernerQPKKTSelectedDenBitBudget cert₀.active c H) ∧
      (∀ g : Fin m, Nat.size (y.price g).den ≤
        spernerQPKKTSelectedDenBitBudget cert₀.active c H) := by
  let D := spernerQPKKTDen v rho M₀ lam w cert₀.active
  let B₀ := 4 * H ^ 6
  let B := D * B₀
  let E := spernerQPKKTEntryCount cert₀.active
  let T := 4 + 6 * Nat.size H
  have hheight : ∀ row col,
      |spernerQPKKTNum v rho M₀ lam w cert₀.active row col| ≤
        (B : ℤ) := by
    intro row col
    have hnat := spernerQPKKTNum_natAbs_le_concrete
      v rho M₀ lam w cert₀.active H hn hm hv hrho hMheight
      hlamHeight hw row col
    have hint :
        (((spernerQPKKTNum v rho M₀ lam w cert₀.active
            row col).natAbs : ℕ) : ℤ) ≤ (B : ℤ) := by
      exact_mod_cast hnat
    simpa only [Int.natCast_natAbs] using hint
  obtain ⟨y, cert, hselectedEq, hxi, hprice⟩ :=
    exists_selected_spernerQPKKT_short_denominators_of_certificate
      v rho M₀ lam w y₀ cert₀ rows cols B hheight
      hM₀ hlam selected hselected hselectedOptimal
  have hB₀size : Nat.size B₀ ≤ T := by
    have hmul := size_mul_le 4 (H ^ 6)
    have hpow := size_pow_le H 6
    have hfour : Nat.size 4 = 3 := by decide
    dsimp [B₀, T]
    omega
  have hDsize : Nat.size D ≤ 1 + E * T := by
    have h := natSize_spernerQPKKTDen_le_concrete
      v rho M₀ lam w cert₀.active H hn hm hv hrho hMheight
      hlamHeight hw
    simpa only [D, E, T, spernerQPKKTEntryCount] using h
  have hBsize : Nat.size B ≤ 1 + (E + 1) * T := by
    calc
      Nat.size B ≤ Nat.size D + Nat.size B₀ :=
        size_mul_le D B₀
      _ ≤ (1 + E * T) + T :=
        Nat.add_le_add hDsize hB₀size
      _ = 1 + (E + 1) * T := by ring
  refine ⟨y, cert, hselectedEq, ?_, ?_⟩
  · intro i
    calc
      Nat.size (y.xi i).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B)) := hxi i
      _ ≤ 4 * (2 + (c + c) *
          ((c + c) + (1 + (E + 1) * T))) :=
        Nat.mul_le_mul_left 4
          (Nat.add_le_add_left
            (Nat.mul_le_mul_left (c + c)
              (Nat.add_le_add_left hBsize (c + c))) 2)
      _ = spernerQPKKTSelectedDenBitBudget cert₀.active c H := by
        rfl
  · intro g
    calc
      Nat.size (y.price g).den ≤
          4 * (2 + (c + c) * ((c + c) + Nat.size B)) := hprice g
      _ ≤ 4 * (2 + (c + c) *
          ((c + c) + (1 + (E + 1) * T))) :=
        Nat.mul_le_mul_left 4
          (Nat.add_le_add_left
            (Nat.mul_le_mul_left (c + c)
              (Nat.add_le_add_left hBsize (c + c))) 2)
      _ = spernerQPKKTSelectedDenBitBudget cert₀.active c H := by
        rfl

end FairDivision.FE
