import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridPublicHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPFiniteUpperProgram
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# One selected input height for the actual FE QP endpoint

The valuation table and Kuhn point get their height from the physical
Boolean query. The caller's rational parameters are included by their
canonical numerator/denominator fields. The chosen common height has
binary size linear in the public query length plus those scalar field
sizes and logarithmic dimension fields.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridQPCommonHeight

open FairDivision.FE
open SpernerRawGridPublicHeight
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds
open CRNT.Analysis.SpernerN

private def queryLength {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ) (p : Pt d s) : ℕ :=
  (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length

/-- A rational's own canonical fields provide a positive numeric height. -/
def rationalCap (q : ℚ) : ℕ :=
  max q.num.natAbs q.den + 1

theorem rationalCap_height (q : ℚ) : Height q (rationalCap q) := by
  constructor <;> dsimp [rationalCap] <;> omega

private theorem max_size_le_sum (a b : ℕ) :
    Nat.size (max a b) ≤ a.size + b.size := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    omega
  · rw [max_eq_left hba]
    omega

theorem rationalCap_size_le (q : ℚ) :
    Nat.size (rationalCap q) ≤
      Nat.size q.num.natAbs + Nat.size q.den + 1 := by
  have hm := max_size_le_sum q.num.natAbs q.den
  have ha := size_add_one_le (max q.num.natAbs q.den)
  dsimp [rationalCap]
  omega

/-- The height is selected from public data and caller-owned rational
parameters, with an explicit dimension margin. -/
def commonHeight {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s) : ℕ :=
  publicHeight v p + rationalCap rho + rationalCap lam +
    rationalCap V + rationalCap epsilon +
    rationalCap (4 * V + 1) +
    (d + 1) + m + spernerQPVarCount (d + 1) m + 1

theorem commonHeight_semantics
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s)
    (hs : 0 < s) :
    let H := commonHeight v rho lam V epsilon p
    1 ≤ H ∧ d + 1 ≤ H ∧ m ≤ H ∧
    spernerQPVarCount (d + 1) m ≤ H ∧
    Height rho H ∧ Height lam H ∧
    Height V H ∧ Height epsilon H ∧
    Height (4 * V + 1) H ∧
    (∀ i g, Height (v i g) H) ∧
    (∀ i, Height (kuhnRationalGridPoint p i) H) := by
  dsimp only
  let H := commonHeight v rho lam V epsilon p
  have hρ := rationalCap_height rho
  have hlam := rationalCap_height lam
  have hV := rationalCap_height V
  have heps := rationalCap_height epsilon
  have hM := rationalCap_height (4 * V + 1)
  have hv := valuation_height_of_public_word v p
  have hw := grid_height_of_public_word v p hs
  have hpublic : publicHeight v p ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hρC : rationalCap rho ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hlamC : rationalCap lam ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hVC : rationalCap V ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hepsC : rationalCap epsilon ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hMC : rationalCap (4 * V + 1) ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hdim : spernerQPVarCount (d + 1) m ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hn : d + 1 ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hm : m ≤ H := by
    dsimp [H, commonHeight]
    omega
  have hH : 1 ≤ H := by
    dsimp [H, commonHeight]
    omega
  exact ⟨hH, hn, hm, hdim,
    height_mono _ hρ hρC,
    height_mono _ hlam hlamC,
    height_mono _ hV hVC,
    height_mono _ heps hepsC,
    height_mono _ hM hMC,
    (fun i g => height_mono _ (hv i g) hpublic),
    (fun i => height_mono _ (hw i) hpublic)⟩

/-- The binary size of the common height is bounded by the encoded
scalar fields and the physical public query length. -/
theorem commonHeight_size_le
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (rho lam V epsilon : ℚ) (p : Pt d s) :
    let L := queryLength v p
    Nat.size (commonHeight v rho lam V epsilon p) ≤
      30 + 2 * L +
      (rho.num.natAbs.size + rho.den.size) +
      (lam.num.natAbs.size + lam.den.size) +
      (V.num.natAbs.size + V.den.size) +
      (epsilon.num.natAbs.size + epsilon.den.size) +
      ((4 * V + 1).num.natAbs.size +
        (4 * V + 1).den.size) +
      (d + 1).size + m.size +
      (spernerQPVarCount (d + 1) m).size := by
  let L := queryLength v p
  let P := publicHeight v p
  let A := rationalCap rho
  let C := rationalCap lam
  let D := rationalCap V
  let E := rationalCap epsilon
  let F := rationalCap (4 * V + 1)
  let n := d + 1
  let dim := spernerQPVarCount n m
  have hP : P.size = 2 * (L + 1) + 1 := by
    simp [P, publicHeight, L, queryLength, Nat.size_pow]
  have hA := rationalCap_size_le rho
  have hC := rationalCap_size_le lam
  have hD := rationalCap_size_le V
  have hE := rationalCap_size_le epsilon
  have hF := rationalCap_size_le (4 * V + 1)
  have h₁ := size_add_le P A
  have h₂ := size_add_le (P + A) C
  have h₃ := size_add_le (P + A + C) D
  have h₄ := size_add_le (P + A + C + D) E
  have h₅ := size_add_le (P + A + C + D + E) F
  have h₆ := size_add_le (P + A + C + D + E + F) n
  have h₇ := size_add_le (P + A + C + D + E + F + n) m
  have h₈ := size_add_le (P + A + C + D + E + F + n + m) dim
  have h₉ := size_add_one_le
    (P + A + C + D + E + F + n + m + dim)
  change Nat.size (P + A + C + D + E + F + n + m + dim + 1) ≤ _
  dsimp only [P, A, C, D, E, F, n, dim, L] at *
  omega

end FairDivision.FE.SpernerRawGridQPCommonHeight
