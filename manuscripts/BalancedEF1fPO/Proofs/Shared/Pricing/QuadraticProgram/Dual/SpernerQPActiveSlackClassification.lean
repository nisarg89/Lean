import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPMatrix
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTInputBounds
import Lax109476Proofs.RationalReconstruction

/-!
# Exact FE QP active rows from a sufficiently close rational point

Each literal FE QP row has at most two coefficients of magnitude one. A
polynomial denominator bound on the selected rational KKT point therefore
gives a rational gap between zero slack and every positive slack. Once a
feasible approximate QP point is sufficiently close in its strictly convex
`xi,price` coordinates, its `positiveXi` coordinates can be canonicalized to
`max xi 0`, and a fixed rational threshold identifies exactly the tight rows.

This is a mathematical classification interface, not a runtime theorem. The
objective-gap-to-coordinate-distance estimate and a polynomial bound on the
selected KKT point's coordinate denominators are separate dependencies.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalReconstruction

private theorem rat_den_add_le_mul (a b : ℚ) :
    (a + b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)

private theorem rat_den_sub_le_mul (a b : ℚ) :
    (a - b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.sub_den_dvd a b)

/-- The denominator of any literal QP row value has at most two selected
coordinate denominators. -/
theorem spernerQPRowValue_den_le_square {n m : ℕ}
    (y : SpernerRationalQPPoint n m) (D : ℕ) (hD : 1 ≤ D)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (row : SpernerQPRow n m) :
    (spernerQPRowValue row y).den ≤ D ^ 2 := by
  have hsingle (q : ℚ) (hq : q.den ≤ D) : q.den ≤ D ^ 2 := by
    calc
      q.den ≤ D := hq
      _ ≤ D ^ 2 := by nlinarith
  cases row with
  | dual i g =>
      change (y.xi i + y.price g).den ≤ D ^ 2
      calc
        (y.xi i + y.price g).den ≤
            (y.xi i).den * (y.price g).den := rat_den_add_le_mul _ _
        _ ≤ D ^ 2 := by
          simpa only [pow_two, spernerQPVarValue] using
            Nat.mul_le_mul (hcoord (.xi i)) (hcoord (.price g))
  | xiLower i =>
      exact hsingle _ (hcoord (.xi i))
  | xiUpper i =>
      simpa [spernerQPRowValue] using hsingle (y.xi i) (hcoord (.xi i))
  | priceLower g =>
      exact hsingle _ (hcoord (.price g))
  | priceUpper g =>
      simpa [spernerQPRowValue] using hsingle (y.price g) (hcoord (.price g))
  | positiveLower i =>
      exact hsingle _ (hcoord (.positiveXi i))
  | positiveUpper i =>
      simpa [spernerQPRowValue] using hsingle (y.positiveXi i)
        (hcoord (.positiveXi i))
  | positiveAboveXi i =>
      change (y.positiveXi i - y.xi i).den ≤ D ^ 2
      calc
        (y.positiveXi i - y.xi i).den ≤
            (y.positiveXi i).den * (y.xi i).den := rat_den_sub_le_mul _ _
        _ ≤ D ^ 2 := by
          simpa only [pow_two, spernerQPVarValue] using
            Nat.mul_le_mul (hcoord (.positiveXi i)) (hcoord (.xi i))

/-- Uniform denominator bound on the slack of each literal FE QP row. -/
theorem spernerQPRowSlack_den_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (D C : ℕ) (hD : 1 ≤ D)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (row : SpernerQPRow n m) :
    (spernerQPRowValue row y -
      (spernerQPRhs v rho M₀ row).eval w).den ≤ D ^ 2 * C := by
  calc
    _ ≤ (spernerQPRowValue row y).den *
        ((spernerQPRhs v rho M₀ row).eval w).den := rat_den_sub_le_mul _ _
    _ ≤ D ^ 2 * C := Nat.mul_le_mul
      (spernerQPRowValue_den_le_square y D hD hcoord row) (hrhs row)

/-- A feasible selected point's row slack is either zero or at least an
explicit inverse-square rational gap. The gap uses the imported rational
separation theorem and is deliberately coarse. -/
theorem spernerQPRowSlack_zero_or_gap {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ : ℚ)
    (w : Fin n → ℚ) (y : SpernerRationalQPPoint n m)
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hfeasible : SpernerQPMatrixFeasible v rho M₀ w y)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (row : SpernerQPRow n m) :
    let slack := spernerQPRowValue row y -
      (spernerQPRhs v rho M₀ row).eval w
    slack = 0 ∨
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2 ≤ slack := by
  dsimp only
  let slack : ℚ := spernerQPRowValue row y -
    (spernerQPRhs v rho M₀ row).eval w
  have hsnonneg : 0 ≤ slack := sub_nonneg.mpr (hfeasible row)
  by_cases hz : slack = 0
  · exact Or.inl hz
  · right
    have hden : slack.den ≤ D ^ 2 * C :=
      spernerQPRowSlack_den_le v rho M₀ w y D C hD hcoord hrhs row
    have hS : 1 ≤ D ^ 2 * C := by nlinarith
    have hgap := rational_gap slack 0 (D ^ 2 * C) hden
      (by simpa using hS) hz
    simpa [sub_zero, abs_of_nonneg hsnonneg] using hgap

/-- Every literal row value is two-Lipschitz in the coordinate sup norm. -/
theorem spernerQPRowValue_close {n m : ℕ}
    (x y : SpernerRationalQPPoint n m) (η : ℚ)
    (hη : 0 ≤ η)
    (hxi : ∀ i, |x.xi i - y.xi i| ≤ η)
    (hprice : ∀ g, |x.price g - y.price g| ≤ η)
    (hu : ∀ i, |x.positiveXi i - y.positiveXi i| ≤ η)
    (row : SpernerQPRow n m) :
    |spernerQPRowValue row x - spernerQPRowValue row y| ≤ 2 * η := by
  cases row with
  | dual i g =>
      calc
        _ = |(x.xi i - y.xi i) + (x.price g - y.price g)| := by
          congr 1; simp only [spernerQPRowValue]; ring
        _ ≤ |x.xi i - y.xi i| + |x.price g - y.price g| := abs_add_le _ _
        _ ≤ 2 * η := by linarith [hxi i, hprice g]
  | xiLower i =>
      simpa only [spernerQPRowValue] using (hxi i).trans (by linarith)
  | xiUpper i =>
      calc
        _ = |-(x.xi i - y.xi i)| := by
          congr 1; simp only [spernerQPRowValue]; ring
        _ = |x.xi i - y.xi i| := abs_neg _
        _ ≤ 2 * η := (hxi i).trans (by linarith)
  | priceLower g =>
      simpa only [spernerQPRowValue] using (hprice g).trans (by linarith)
  | priceUpper g =>
      calc
        _ = |-(x.price g - y.price g)| := by
          congr 1; simp only [spernerQPRowValue]; ring
        _ = |x.price g - y.price g| := abs_neg _
        _ ≤ 2 * η := (hprice g).trans (by linarith)
  | positiveLower i =>
      simpa only [spernerQPRowValue] using (hu i).trans (by linarith)
  | positiveUpper i =>
      calc
        _ = |-(x.positiveXi i - y.positiveXi i)| := by
          congr 1; simp only [spernerQPRowValue]; ring
        _ = |x.positiveXi i - y.positiveXi i| := abs_neg _
        _ ≤ 2 * η := (hu i).trans (by linarith)
  | positiveAboveXi i =>
      calc
        _ = |(x.positiveXi i - y.positiveXi i) -
            (x.xi i - y.xi i)| := by
          congr 1; simp only [spernerQPRowValue]; ring
        _ ≤ |x.positiveXi i - y.positiveXi i| +
            |x.xi i - y.xi i| := by
              have htriangle := abs_sub_le
                (x.positiveXi i - y.positiveXi i) 0
                (x.xi i - y.xi i)
              simpa only [sub_zero, zero_sub, abs_neg] using htriangle
        _ ≤ 2 * η := by linarith [hu i, hxi i]

/-- Canonicalization inherits the approximation bound on the auxiliary
positive-part coordinates from the bound on `xi`. -/
theorem spernerQPPositivePart_coordinates_close {n m : ℕ}
    (x y : SpernerRationalQPPoint n m) (η : ℚ)
    (hxi : ∀ i, |x.xi i - y.xi i| ≤ η)
    (hyu : ∀ i, y.positiveXi i = max (y.xi i) 0) :
    ∀ i, |(spernerQPPositivePart x).positiveXi i -
      y.positiveXi i| ≤ η := by
  intro i
  simp only [spernerQPPositivePart, hyu i]
  exact (abs_max_sub_max_le_abs (x.xi i) (y.xi i) 0).trans (hxi i)

/-- A polynomial-denominator selected KKT point has exactly the rows whose
canonical approximate slack lies below the explicit rational midpoint.
The reported approximate point is also a feasible QP point after
canonicalization. -/
theorem spernerQPActive_iff_canonicalApprox_slack_le {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (y x : SpernerRationalQPPoint n m)
    (D C : ℕ) (η : ℚ)
    (hM₀ : 0 ≤ M₀) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hη : 0 ≤ η)
    (hsmall : 4 * η <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2)
    (hy : IsSpernerRationalQPOptimum v
      (spernerRationalWeight n rho w) M₀ lam y)
    (hx : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x)
    (hcoord : ∀ col : SpernerQPVar n m,
      (spernerQPVarValue y col).den ≤ D)
    (hrhs : ∀ row : SpernerQPRow n m,
      ((spernerQPRhs v rho M₀ row).eval w).den ≤ C)
    (hxi : ∀ i, |x.xi i - y.xi i| ≤ η)
    (hprice : ∀ g, |x.price g - y.price g| ≤ η) :
    SpernerRationalQPFeasible v (spernerRationalWeight n rho w)
      M₀ (spernerQPPositivePart x) ∧
      ∀ row : SpernerQPRow n m,
        (spernerQPRowValue row y =
          (spernerQPRhs v rho M₀ row).eval w) ↔
        (spernerQPRowValue row (spernerQPPositivePart x) -
          (spernerQPRhs v rho M₀ row).eval w ≤
          ((1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2) / 2) := by
  let x' := spernerQPPositivePart x
  have hx' : SpernerRationalQPFeasible v
      (spernerRationalWeight n rho w) M₀ x' :=
    spernerQPPositivePart_feasible v
      (spernerRationalWeight n rho w) M₀ hM₀ x hx
  refine ⟨hx', ?_⟩
  have hyu : ∀ i, y.positiveXi i = max (y.xi i) 0 :=
    spernerRationalQPOptimum_positivePart v
      (spernerRationalWeight n rho w) M₀ lam hM₀ y hy
  have hu : ∀ i, |x'.positiveXi i - y.positiveXi i| ≤ η :=
    spernerQPPositivePart_coordinates_close x y η hxi hyu
  have hyMatrix : SpernerQPMatrixFeasible v rho M₀ w y :=
    (spernerQPMatrixFeasible_iff v rho M₀ w y).mpr hy.1
  intro row
  let sy : ℚ := spernerQPRowValue row y -
    (spernerQPRhs v rho M₀ row).eval w
  let sx : ℚ := spernerQPRowValue row x' -
    (spernerQPRhs v rho M₀ row).eval w
  let γ : ℚ := (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2
  have hclose : |sx - sy| ≤ 2 * η := by
    have heq : sx - sy =
        spernerQPRowValue row x' - spernerQPRowValue row y := by
      dsimp [sx, sy]
      ring
    rw [heq]
    exact spernerQPRowValue_close x' y η hη hxi hprice hu row
  have hgap : sy = 0 ∨ γ ≤ sy := by
    simpa only [sy, γ] using
      spernerQPRowSlack_zero_or_gap v rho M₀ w y
        D C hD hC hyMatrix hcoord hrhs row
  change 4 * η < γ at hsmall
  constructor
  · intro htight
    have hzero : sy = 0 := sub_eq_zero.mpr htight
    have hupper := (abs_le.mp hclose).2
    change sx ≤ γ / 2
    linarith
  · intro htest
    change sx ≤ γ / 2 at htest
    by_contra hne
    have hnonzero : sy ≠ 0 := by
      intro hz
      apply hne
      exact sub_eq_zero.mp hz
    have hpositive : γ ≤ sy := hgap.resolve_left hnonzero
    have hlower := (abs_le.mp hclose).1
    linarith

end FairDivision.FE
