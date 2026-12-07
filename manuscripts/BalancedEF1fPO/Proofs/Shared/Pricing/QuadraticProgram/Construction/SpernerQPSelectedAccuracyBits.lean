import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPSelectedAccuracyHeight
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridQPSplitHeights
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Polynomial binary size of FE QP accuracy chosen from Hclass

These are bit bounds, not bounds by the numeric classifier height. The
selected bisection tolerance and turn count depend only on Hclass. The
search height is bounded after those parameters have been chosen.

-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPSelectedAccuracyBits

open FairDivision.FE
open SpernerQPSelectedAccuracyChoice
open SpernerQPSelectedAccuracyHeight
open SpernerRawGridQPCommonHeight
open SpernerRawGridQPSplitHeights
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

private def P (n m Hclass : ℕ) : ℕ :=
  spernerQPKKTSelectedFullPolynomialDenBitBudget n m Hclass

theorem resolutionHeight_size_le (n m Hclass : ℕ) :
    (resolutionHeight n m Hclass).size ≤
      25 + 4 * P n m Hclass + 12 * Hclass.size := by
  let D := spernerQPKKTSelectedFullCoordinateDenCap n m Hclass
  let C := 4 * Hclass ^ 6
  let Q := D ^ 2 * C
  have hD : D.size = P n m Hclass + 1 := by
    simp [D, P, spernerQPKKTSelectedFullCoordinateDenCap,
      Nat.size_pow]
  have hCpow := size_pow_le Hclass 6
  have hC := size_mul_le 4 (Hclass ^ 6)
  have hDpow := size_pow_le D 2
  have hQ := size_mul_le (D ^ 2) C
  have hQpow := size_pow_le Q 2
  have hT := size_mul_le (Q ^ 2) 8
  have h4 : Nat.size 4 = 3 := by decide
  have h8 : Nat.size 8 = 4 := by decide
  change (Q ^ 2 * 8).size ≤ _
  dsimp only [C,Q] at hQ hQpow hT ⊢
  omega

theorem targetHeight_size_le (n m Hclass : ℕ) :
    (targetHeight n m Hclass).size ≤
      51 + 8 * P n m Hclass + 25 * Hclass.size := by
  have hR := resolutionHeight_size_le n m Hclass
  have hpow := size_pow_le (resolutionHeight n m Hclass) 2
  have hmul := size_mul_le Hclass
    ((resolutionHeight n m Hclass) ^ 2)
  dsimp only [targetHeight]
  omega

theorem toleranceHeight_size_le (n m Hclass : ℕ) :
    (toleranceHeight n m Hclass).size ≤
      55 + 8 * P n m Hclass + 25 * Hclass.size := by
  have hT := targetHeight_size_le n m Hclass
  have hm := size_mul_le (targetHeight n m Hclass) 8
  have h8 : Nat.size 8 = 4 := by decide
  dsimp only [toleranceHeight]
  omega

/-- The bisection turn count is polynomial in the dimensions and the
binary length of Hclass. Crucially, it does not depend on Hsearch. -/
theorem selectedTurns_le_polynomial
    (n m Hclass : ℕ) (lam V : ℚ)
    (hH : 1 ≤ Hclass)
    (hd : spernerQPVarCount n m ≤ Hclass) (hm : m ≤ Hclass)
    (hlam : Height lam Hclass) (hV : Height V Hclass) :
    selectedTurns n m Hclass lam V ≤
      250 + 24 * P n m Hclass + 90 * Hclass.size := by
  let F := spernerQPThresholdBallEnvelope n m lam V
  let t := targetGap n m Hclass lam
  let eps := selectedTolerance n m Hclass lam
  let Fh := 8192 * Hclass ^ 6
  let Th := targetHeight n m Hclass
  let Eh := toleranceHeight n m Hclass
  have hF : Height F Fh :=
    envelope_height n m Hclass lam V hH hd hm hlam hV
  have ht : Height t Th := targetGap_height n m Hclass lam hH hlam
  have heps : Height eps Eh :=
    selectedTolerance_height n m Hclass lam hH hlam
  have hFcap := rationalCap_size_le F
  have hEcap := rationalCap_size_le eps
  have hFnum := Nat.size_le_size hF.1
  have hFden := Nat.size_le_size hF.2
  have hEnum := Nat.size_le_size heps.1
  have hEden := Nat.size_le_size heps.2
  have htden := Nat.size_le_size ht.2
  have hFpow := size_pow_le Hclass 6
  have hFh := size_mul_le 8192 (Hclass ^ 6)
  have hTh := targetHeight_size_le n m Hclass
  have hEh := toleranceHeight_size_le n m Hclass
  have h8192 : Nat.size 8192 = 14 := by decide
  have htwo := size_mul_le 2 (rationalCap F)
  have hadd := size_add_le (2 * rationalCap F) (rationalCap eps)
  have hfour := size_mul_le 4
    (2 * rationalCap F + rationalCap eps)
  have hM := size_mul_le
    (4 * (2 * rationalCap F + rationalCap eps)) t.den
  have h2 : Nat.size 2 = 2 := by decide
  have h4 : Nat.size 4 = 3 := by decide
  change (4 * (2 * rationalCap F + rationalCap eps) * t.den).size ≤ _
  dsimp only [Fh,Th,Eh] at hFnum hFden hEnum hEden htden
  omega

/-- Once epsilon has been selected from Hclass, Hsearch has polynomial
binary size in the same input parameters. -/
theorem searchHeight_size_le_after_selection
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V : ℚ) (p : CRNT.Analysis.SpernerN.Pt d s)
    (Hclass : ℕ)
    (hclass : classificationHeight v rho lam V p = Hclass)
    (hH : 1 ≤ Hclass) (hlam : Height lam Hclass) :
    let eps := selectedTolerance (d + 1) m Hclass lam
    (searchHeight v rho lam V eps p).size ≤
      130 + 16 * P (d + 1) m Hclass + 52 * Hclass.size := by
  dsimp only
  let eps := selectedTolerance (d + 1) m Hclass lam
  let Eh := toleranceHeight (d + 1) m Hclass
  have heps : Height eps Eh :=
    selectedTolerance_height (d + 1) m Hclass lam hH hlam
  have hcap := rationalCap_size_le eps
  have hnum := Nat.size_le_size heps.1
  have hden := Nat.size_le_size heps.2
  have hEh := toleranceHeight_size_le (d + 1) m Hclass
  have hbase : searchHeight v rho lam V eps p ≤
      classificationHeight v rho lam V p + rationalCap eps := by
    dsimp [searchHeight, classificationHeight, commonHeight]
    omega
  have hsearch : searchHeight v rho lam V eps p ≤
      Hclass + rationalCap eps := by simpa only [hclass] using hbase
  have hsize := Nat.size_le_size hsearch
  have hadd := size_add_le Hclass (rationalCap eps)
  dsimp only [eps,Eh] at hcap hnum hden hsize hadd ⊢
  omega

end FairDivision.FE.SpernerQPSelectedAccuracyBits
