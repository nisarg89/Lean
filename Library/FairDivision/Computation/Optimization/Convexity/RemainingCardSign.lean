import FairDivision.Computation.Optimization.Convexity.EndpointRemovalRealization
import FairDivision.Computation.Optimization.Duality.DualSlack

/-!
# Sign of the remaining row-potential charge

Under complementary-slackness row signs, the chosen own and target
removals leave a nonpositive row-potential contribution in the dual
fairness comparison.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

theorem remaining_card_row_charge_nonpos {n m : ℕ}
    (hmod : m % n ≠ 0)
    (A : BalancedAllocation n m) (ξ : Fin n → ℝ)
    (i j : Fin n) (c g : Option (Fin m))
    (hc : IsAllowedRemoval A i c)
    (hg : IsAllowedRemoval A j g)
    (hcnone : c = none → 0 ≤ ξ i)
    (hshortSign : (bundle A.1 i).card = m / n → ξ i ≤ 0)
    (hlongSign : (bundle A.1 i).card = m / n + 1 → 0 ≤ ξ i) :
    (((bundleAfterRemoval A j g).card : ℝ) -
      ((bundleAfterRemoval A i c).card : ℝ)) * ξ i ≤ 0 := by
  let r := m / n
  have hSize (a : Fin n) :
      (bundle A.1 a).card = r ∨ (bundle A.1 a).card = r + 1 := by
    rcases A.2 a with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [r, upperSize, hmod] using h)
  by_cases hneg : ξ i < 0
  · have hOwnShort : (bundle A.1 i).card = r := by
      rcases hSize i with h | h
      · exact h
      · have hnonneg := hlongSign h
        linarith
    have hOwnCard : (bundleAfterRemoval A i c).card = r - 1 := by
      cases c with
      | none =>
          have hnonneg := hcnone rfl
          linarith
      | some x =>
          have hx : x ∈ bundle A.1 i := hc
          simp [bundleAfterRemoval, Finset.card_erase_of_mem hx, hOwnShort]
    have hTargetCard : r - 1 ≤ (bundleAfterRemoval A j g).card := by
      cases g with
      | none =>
          have hJ : (bundle A.1 j).card = r := hg.2
          simp [bundleAfterRemoval, hJ]
      | some x =>
          have hx : x ∈ bundle A.1 j := hg
          simp only [bundleAfterRemoval, Option.elim_some,
            Finset.card_erase_of_mem hx]
          rcases hSize j with h | h <;> omega
    have hCard : (bundleAfterRemoval A i c).card ≤
        (bundleAfterRemoval A j g).card := by
      rw [hOwnCard]
      exact hTargetCard
    have hCast : ((bundleAfterRemoval A i c).card : ℝ) ≤
        ((bundleAfterRemoval A j g).card : ℝ) := by exact_mod_cast hCard
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hCast) (le_of_lt hneg)
  by_cases hpos : 0 < ξ i
  · have hOwnLong : (bundle A.1 i).card = r + 1 := by
      rcases hSize i with h | h
      · have hnonpos := hshortSign h
        linarith
      · exact h
    have hOwnCard : (bundleAfterRemoval A i c).card = r := by
      cases c with
      | none =>
          have hI : (bundle A.1 i).card = r := hc.2
          omega
      | some x =>
          have hx : x ∈ bundle A.1 i := hc
          simp [bundleAfterRemoval, Finset.card_erase_of_mem hx, hOwnLong]
    have hTargetCard : (bundleAfterRemoval A j g).card ≤ r := by
      cases g with
      | none =>
          have hJ : (bundle A.1 j).card = r := hg.2
          simp [bundleAfterRemoval, hJ]
      | some x =>
          have hx : x ∈ bundle A.1 j := hg
          simp only [bundleAfterRemoval, Option.elim_some,
            Finset.card_erase_of_mem hx]
          rcases hSize j with h | h <;> omega
    have hCard : (bundleAfterRemoval A j g).card ≤
        (bundleAfterRemoval A i c).card := by
      rw [hOwnCard]
      exact hTargetCard
    have hCast : ((bundleAfterRemoval A j g).card : ℝ) ≤
        ((bundleAfterRemoval A i c).card : ℝ) := by exact_mod_cast hCard
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hCast) (le_of_lt hpos)
  have hzero : ξ i = 0 := by linarith
  simp [hzero]

end FairDivision.Optimization
