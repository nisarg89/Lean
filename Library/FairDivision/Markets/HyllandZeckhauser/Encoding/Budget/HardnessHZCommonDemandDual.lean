import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandAttainment

/-!
# Common demand dual for identical HZ buyer rows

The attained individual dual comes from the compiled finite LP theorem.
Identical valuation rows then share the same pair of multipliers. This is
an existence statement; it makes no algorithmic or bit-runtime claim.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A nonempty population with identical utility rows can use one
attained demand dual when a zero-price, zero-value filler exists. -/
theorem exists_hzCommonDemandDual_of_identicalRows {A : ℕ}
    (u : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (I : Finset (Fin A)) (hI : I.Nonempty)
    (hu : ∀ i ∈ I, ∀ g, u i g ≤ 1)
    (hrows : ∀ i ∈ I, ∀ j ∈ I, u i = u j)
    (g₀ : Fin A) (hp₀ : p g₀ = 0)
    (hu₀ : ∀ i ∈ I, u i g₀ = 0) :
    ∃ β μ : ℝ, ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨β, μ, hdual⟩ := exists_hzDemandDual
    (u i₀) p g₀ (hu i₀ hi₀) hp₀ (hu₀ i₀ hi₀)
  refine ⟨β, μ, ?_⟩
  intro i hi
  rw [hrows i hi i₀ hi₀]
  exact hdual

end FairDivision.FE.Hardness
