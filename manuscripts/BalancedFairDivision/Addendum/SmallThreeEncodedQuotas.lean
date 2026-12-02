import BalancedFairDivision.Addendum.SmallThreeRoundingSupport
import BalancedFairDivision.Addendum.SmallThreeResidualMass
import BalancedFairDivision.Addendum.SmallThreeCutIncidence

/-! Encode the exact residual quotas in the admissible classifier range. -/

set_option autoImplicit false

open scoped BigOperators

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision SmallThreeGridModel SmallThreeRoundingWeights SmallThreeCutIncidence
open ThreeAgentRoundingClassification

/-- The residual bounds imply both the admissible quotas and the correct remainder. -/
theorem exists_encoded_quotas {m : ℕ} (hm : 0 < m) (F : GridFace m)
    (hcover : ∀ g, (allowedAt hm F g).Nonempty)
    (hCore : ∀ s, (frozenCore hcover s).card ≤ m / 3)
    (hBounds : ∀ s, 0 < 3 * (m / 3 - (frozenCore hcover s).card) + m % 3 ∧
      3 * (m / 3 - (frozenCore hcover s).card) + m % 3 < 3 * (partialAllowed hm F s).card) :
    ∃ quota : Quotas (partialItems hm F).card,
      admissible (encodeSupport hm F) quota = true ∧
      (∀ s, (quota s).val = m / 3 - (frozenCore hcover s).card) ∧ rho quota = m % 3 := by
  obtain ⟨_, hFour, hInc⟩ := roundingFace_cutBounds hm F
  let l := (partialItems hm F).card
  have hcap (s : Fin 3) : (partialAllowed hm F s).card ≤ l :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hpos : 1 ≤ l := by
    have ha := (hBounds 0).2
    have hb := hcap 0
    omega
  let quota : Quotas l := fun s => ⟨m / 3 - (frozenCore hcover s).card, by
    have ha := (hBounds s).2
    have hb := hcap s
    omega⟩
  have hQuota (s : Fin 3) : (quota s).val = m / 3 - (frozenCore hcover s).card := rfl
  have hsum : quotaSum quota + m % 3 = l := by
    have hcores := sum_frozenCore_card hcover
    rw [Fin.sum_univ_three] at hcores
    change (frozenCore hcover 0).card + (frozenCore hcover 1).card +
      (frozenCore hcover 2).card = m - l at hcores
    have hlm : l ≤ m := by
      simpa [l] using Finset.card_le_univ (partialItems hm F)
    rw [quotaSum_eq_sum, Fin.sum_univ_three]
    simp only [hQuota]
    have h₀ := hCore 0
    have h₁ := hCore 1
    have h₂ := hCore 2
    omega
  have hRho : rho quota = m % 3 := by
    change l - quotaSum quota = m % 3
    omega
  refine ⟨quota, ?_, hQuota, hRho⟩
  apply (admissible_iff (encodeSupport hm F) quota).2
  refine ⟨⟨hpos, hFour, by omega, by rw [hRho]; omega, ?_⟩, ?_⟩
  · rw [sum_encodedDegree_eq_incidence]
    exact hInc
  · intro s
    rw [hQuota, hRho, encodedDegree_eq_capacity]
    exact hBounds s

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
