import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPSolver
import Mathlib.Tactic

/-!
# Exact rational minimal supporting prices

At fixed rational welfare weights and row potentials, the paper's
minimum nonnegative price is the maximum of finitely many rational
surpluses and zero. This produces identical prices on identical
columns and zero price on globally valueless columns.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

/-- Minimum nonnegative price supporting the rational agent rows. -/
def minimalPriceRat {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) : ℚ :=
  let hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  max 0 (Finset.univ.sup' hne
    (fun i => α i * w i g - ξ i))

theorem minimalPriceRat_nonneg {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (g : Fin A) :
    0 ≤ minimalPriceRat hA w α ξ g := by
  unfold minimalPriceRat
  exact le_max_left _ _

theorem minimalPriceRat_supports {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ) (i g : Fin A) :
    α i * w i g ≤ ξ i + minimalPriceRat hA w α ξ g := by
  unfold minimalPriceRat
  have hsup : α i * w i g - ξ i ≤
      Finset.univ.sup'
        (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset (Fin A)).Nonempty)
        (fun j => α j * w j g - ξ j) :=
    Finset.le_sup'
      (fun j : Fin A => α j * w j g - ξ j)
      (Finset.mem_univ i)
  linarith [le_max_right (0 : ℚ)
    (Finset.univ.sup'
      (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin A)).Nonempty)
      (fun j => α j * w j g - ξ j))]

theorem minimalPriceRat_le {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ p : Fin A → ℚ)
    (hp : ∀ i g, α i * w i g ≤ ξ i + p g)
    (hp0 : ∀ g, 0 ≤ p g) (g : Fin A) :
    minimalPriceRat hA w α ξ g ≤ p g := by
  unfold minimalPriceRat
  apply max_le (hp0 g)
  apply Finset.sup'_le
  intro i _
  linarith [hp i g]

theorem minimalPriceRat_identical {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ)
    (g h : Fin A) (hcols : ∀ i, w i g = w i h) :
    minimalPriceRat hA w α ξ g =
      minimalPriceRat hA w α ξ h := by
  unfold minimalPriceRat
  have heq : (fun i : Fin A => α i * w i g - ξ i) =
      (fun i : Fin A => α i * w i h - ξ i) := by
    funext i
    rw [hcols i]
  rw [heq]

theorem minimalPriceRat_zeroColumn {A : ℕ}
    (hA : 0 < A)
    (w : Fin A → Fin A → ℚ)
    (α ξ : Fin A → ℚ)
    (hξ : ∀ i, 0 ≤ ξ i)
    (g : Fin A) (hzero : ∀ i, w i g = 0) :
    minimalPriceRat hA w α ξ g = 0 := by
  unfold minimalPriceRat
  have hsup : Finset.univ.sup'
      (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin A)).Nonempty)
      (fun i => α i * w i g - ξ i) ≤ 0 := by
    apply Finset.sup'_le
    intro i _
    rw [hzero i]
    simpa using neg_nonpos.mpr (hξ i)
  exact max_eq_left hsup

end RationalCommonLP
end FairDivision.FE.Hardness
