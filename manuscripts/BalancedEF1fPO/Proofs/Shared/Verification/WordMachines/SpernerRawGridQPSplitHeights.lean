import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridQPCommonHeight
import Mathlib.Tactic

/-!
# Separate active-resolution and threshold-search input heights

The exact KKT active-set resolution must be fixed before choosing the
approximation tolerance. Its input height therefore excludes epsilon.
The threshold-search height includes epsilon, since its radius and
bisection arithmetic depend on that tolerance. Keeping these as two
parameters avoids a self-referential accuracy inequality.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridQPSplitHeights

open FairDivision.FE
open SpernerRawGridQPCommonHeight
open Lax109476Proofs.RationalArithmeticBounds
open CRNT.Analysis.SpernerN

/-- Fixed before the approximation tolerance is chosen. -/
def classificationHeight {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V : ℚ) (p : Pt d s) : ℕ :=
  commonHeight v rho lam V 0 p

/-- The actual ellipsoid search height may increase with epsilon. -/
def searchHeight {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s) : ℕ :=
  commonHeight v rho lam V epsilon p

theorem classificationHeight_le_searchHeight
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s) :
    classificationHeight v rho lam V p ≤
      searchHeight v rho lam V epsilon p := by
  have hzero : rationalCap (0 : ℚ) = 2 := by
    simp [rationalCap]
  have heps : 2 ≤ rationalCap epsilon := by
    dsimp [rationalCap]
    have hden : 1 ≤ epsilon.den := epsilon.den_pos
    omega
  dsimp [classificationHeight, searchHeight, commonHeight]
  rw [hzero]
  omega

/-- All coefficients relevant to selected-KKT denominator and active
row resolution are bounded before epsilon is chosen. -/
theorem classificationHeight_semantics
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V : ℚ) (p : Pt d s) (hs : 0 < s) :
    let H := classificationHeight v rho lam V p
    1 ≤ H ∧ d + 1 ≤ H ∧ m ≤ H ∧
    spernerQPVarCount (d + 1) m ≤ H ∧
    Height rho H ∧ Height lam H ∧
    Height V H ∧ Height (4 * V + 1) H ∧
    (∀ i g, Height (v i g) H) ∧
    (∀ i, Height (kuhnRationalGridPoint p i) H) := by
  dsimp only
  obtain ⟨hH, hn, hm, hdim, hρ, hlam,
    hV, _, hM₀, hv, hw⟩ :=
    commonHeight_semantics v rho lam V (0 : ℚ) p hs
  exact ⟨hH, hn, hm, hdim, hρ, hlam,
    hV, hM₀, hv, hw⟩

/-- The larger search height covers epsilon as well. -/
theorem searchHeight_semantics
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s)
    (hs : 0 < s) :
    let H := searchHeight v rho lam V epsilon p
    1 ≤ H ∧ d + 1 ≤ H ∧ m ≤ H ∧
    spernerQPVarCount (d + 1) m ≤ H ∧
    Height rho H ∧ Height lam H ∧
    Height V H ∧ Height epsilon H ∧
    Height (4 * V + 1) H ∧
    (∀ i g, Height (v i g) H) ∧
    (∀ i, Height (kuhnRationalGridPoint p i) H) := by
  simpa only [searchHeight] using
    commonHeight_semantics v rho lam V epsilon p hs

end FairDivision.FE.SpernerRawGridQPSplitHeights
