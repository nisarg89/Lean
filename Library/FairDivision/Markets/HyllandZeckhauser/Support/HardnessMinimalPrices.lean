import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSpendingComparison

/-!
# Minimal supporting prices for a matching market

This isolates the normalization at the end of the manuscript's common-
improvement dual lemma. It assumes a feasible dual witness, and replaces its
prices by the smallest nonnegative prices allowed by the item inequalities.
The existence of an optimal dual witness remains a separate obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The smallest nonnegative supporting price for a good at fixed welfare
weights and row potentials. The market has at least one agent. -/
def minimalMatchingPrice {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) (g : Fin A) : ℝ :=
  let hne : (Finset.univ : Finset (Fin A)).Nonempty :=
    ⟨⟨0, hA⟩, Finset.mem_univ _⟩
  max 0 (Finset.univ.sup' hne (fun i => α i * w i g - ξ i))

theorem minimalMatchingPrice_nonneg {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) (g : Fin A) :
    0 ≤ minimalMatchingPrice hA w α ξ g := by
  unfold minimalMatchingPrice
  exact le_max_left _ _

theorem minimalMatchingPrice_supports {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) (i g : Fin A) :
    α i * w i g ≤ ξ i + minimalMatchingPrice hA w α ξ g := by
  unfold minimalMatchingPrice
  have hsup : α i * w i g - ξ i ≤
      Finset.univ.sup' (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin A)).Nonempty)
        (fun j => α j * w j g - ξ j) :=
    Finset.le_sup' (fun j : Fin A => α j * w j g - ξ j) (Finset.mem_univ i)
  have hmax : Finset.univ.sup'
      (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin A)).Nonempty)
      (fun j => α j * w j g - ξ j) ≤
        max 0 (Finset.univ.sup'
          (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
            (Finset.univ : Finset (Fin A)).Nonempty)
          (fun j => α j * w j g - ξ j)) := le_max_right _ _
  linarith


/-- Minimal prices yield an explicit feasible support witness. The slack is
computed from the same allocation and is nonnegative for a matching. -/
theorem minimalMatchingPrice_supportWitness {A : ℕ} (hA : 0 < A)
    (w x : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ) :
    IsMatchingPriceSupport w x α ξ (minimalMatchingPrice hA w α ξ)
      (fun i => ξ i + matchingSpending (minimalMatchingPrice hA w α ξ) x i -
        α i * crossValue w x i i) := by
  constructor
  · exact minimalMatchingPrice_supports hA w α ξ
  · intro i
    rfl

/-- Minimal prices never exceed any other nonnegative feasible price vector. -/
theorem minimalMatchingPrice_le {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ p : Fin A → ℝ)
    (hp : ∀ i g, α i * w i g ≤ ξ i + p g)
    (hp_nonneg : ∀ g, 0 ≤ p g) (g : Fin A) :
    minimalMatchingPrice hA w α ξ g ≤ p g := by
  unfold minimalMatchingPrice
  apply max_le (hp_nonneg g)
  apply Finset.sup'_le
  intro i _
  linarith [hp i g]

/-- Identically valued columns receive equal minimal prices. -/
theorem minimalMatchingPrice_identical {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ)
    (g h : Fin A) (hcols : ∀ i, w i g = w i h) :
    minimalMatchingPrice hA w α ξ g =
      minimalMatchingPrice hA w α ξ h := by
  unfold minimalMatchingPrice
  have hf : (fun i : Fin A => α i * w i g - ξ i) =
      (fun i : Fin A => α i * w i h - ξ i) := by
    funext i
    rw [hcols i]
  rw [hf]

/-- A globally zero column receives zero minimal price when row potentials
are nonnegative. -/
theorem minimalMatchingPrice_zeroColumn {A : ℕ} (hA : 0 < A)
    (w : Fin A → Fin A → ℝ) (α ξ : Fin A → ℝ)
    (hξ : ∀ i, 0 ≤ ξ i) (g : Fin A)
    (hzero : ∀ i, w i g = 0) :
    minimalMatchingPrice hA w α ξ g = 0 := by
  unfold minimalMatchingPrice
  have hsup : Finset.univ.sup'
      (⟨⟨0, hA⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin A)).Nonempty)
      (fun i => α i * w i g - ξ i) ≤ 0 := by
    apply Finset.sup'_le
    intro i _
    rw [hzero i]
    simp only [mul_zero, zero_sub]
    exact neg_nonpos.mpr (hξ i)
  exact max_eq_left hsup

end FairDivision.FE.Hardness
