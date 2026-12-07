import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteRowSlack
import BalancedEF1fPO.Proofs.Manuscript.Verification.Rational.FiniteEndpointRemoval

/-!
# The finite FE remaining-row-potential charge

At zero dual gap the remaining row charge is nonpositive. With a gap of
at most `δ`, the manuscript bounds it by `2δ`. Outside the central band
`[-δ,δ]` the same cardinality argument still makes it nonpositive; in
the central band the cardinality coefficient has magnitude at most two.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- The possible number of remaining items stays within one of the
short balanced cardinality. -/
private theorem remaining_card_bounds {n m : ℕ}
    (hmod : m % n ≠ 0)
    (A : BalancedAllocation n m) (i : Fin n)
    (o : Option (Fin m)) (ho : IsAllowedRemoval A i o) :
    m / n - 1 ≤ (bundleAfterRemoval A i o).card ∧
      (bundleAfterRemoval A i o).card ≤ m / n + 1 := by
  have hsize : (bundle A.1 i).card = m / n ∨
      (bundle A.1 i).card = m / n + 1 := by
    rcases A.2 i with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [upperSize, hmod] using h)
  cases o with
  | none =>
      have hshort : (bundle A.1 i).card = m / n := ho.2
      simp [bundleAfterRemoval, hshort]
  | some g =>
      have hg : g ∈ bundle A.1 i := ho
      simp only [bundleAfterRemoval, Option.elim_some,
        Finset.card_erase_of_mem hg]
      rcases hsize with h | h <;> omega

/-- A finite duality gap bounds the remaining row charge by `2δ` for
the endpoint removals used in the manuscript. -/
theorem remaining_card_row_charge_le_two_delta {n m : ℕ}
    (hmod : m % n ≠ 0)
    (A : BalancedAllocation n m) (ξ : Fin n → ℝ)
    (i j : Fin n) (c g : Option (Fin m))
    (hc : IsAllowedRemoval A i c)
    (hg : IsAllowedRemoval A j g)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hcnone : c = none → -δ ≤ ξ i)
    (hrow : rowSlack A.1 ξ i ≤ δ) :
    (((bundleAfterRemoval A j g).card : ℝ) -
      ((bundleAfterRemoval A i c).card : ℝ)) * ξ i ≤ 2 * δ := by
  let r := m / n
  let O := bundleAfterRemoval A i c
  let T := bundleAfterRemoval A j g
  have hsize (a : Fin n) :
      (bundle A.1 a).card = r ∨
        (bundle A.1 a).card = r + 1 := by
    rcases A.2 a with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [r, upperSize, hmod] using h)
  have hshortSign : (bundle A.1 i).card = r → ξ i ≤ δ := by
    intro hcard
    have hextra : rowExtra A.1 i = 0 := by simp [rowExtra, r, hcard]
    have hmax : ξ i ≤ max (ξ i) 0 := le_max_left _ _
    unfold rowSlack at hrow
    rw [hextra] at hrow
    nlinarith
  have hlongSign : (bundle A.1 i).card = r + 1 → -δ ≤ ξ i := by
    intro hcard
    have hextra : rowExtra A.1 i = 1 := by simp [rowExtra, r, hcard]
    have hmax : 0 ≤ max (ξ i) 0 := le_max_right _ _
    unfold rowSlack at hrow
    rw [hextra] at hrow
    nlinarith
  by_cases hneg : ξ i < -δ
  · have hOwnShort : (bundle A.1 i).card = r := by
      rcases hsize i with h | h
      · exact h
      · have hh := hlongSign h
        linarith
    have hOwnCard : O.card = r - 1 := by
      cases c with
      | none =>
          have hh := hcnone rfl
          linarith
      | some x =>
          have hx : x ∈ bundle A.1 i := hc
          simp [O, bundleAfterRemoval,
            Finset.card_erase_of_mem hx, hOwnShort]
    have hTargetCard : r - 1 ≤ T.card :=
      (remaining_card_bounds hmod A j g hg).1
    have hCard : O.card ≤ T.card := by
      rw [hOwnCard]
      exact hTargetCard
    have hCast : (O.card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast hCard
    have hcharge : 0 ≤ (T.card : ℝ) - (O.card : ℝ) := sub_nonneg.mpr hCast
    have hprod := mul_nonpos_of_nonneg_of_nonpos hcharge
      (by linarith [hneg, hδ] : ξ i ≤ 0)
    linarith
  by_cases hpos : δ < ξ i
  · have hOwnLong : (bundle A.1 i).card = r + 1 := by
      rcases hsize i with h | h
      · have hh := hshortSign h
        linarith
      · exact h
    have hOwnCard : O.card = r := by
      cases c with
      | none =>
          have hshort : (bundle A.1 i).card = r := hc.2
          omega
      | some x =>
          have hx : x ∈ bundle A.1 i := hc
          simp [O, bundleAfterRemoval,
            Finset.card_erase_of_mem hx, hOwnLong]
    have hTargetCard : T.card ≤ r := by
      cases g with
      | none =>
          have hshort : (bundle A.1 j).card = r := hg.2
          simp [T, bundleAfterRemoval, hshort]
      | some x =>
          have hx : x ∈ bundle A.1 j := hg
          simp only [T, bundleAfterRemoval, Option.elim_some,
            Finset.card_erase_of_mem hx]
          rcases hsize j with h | h <;> omega
    have hCard : T.card ≤ O.card := by
      rw [hOwnCard]
      exact hTargetCard
    have hCast : (T.card : ℝ) ≤ (O.card : ℝ) := by
      exact_mod_cast hCard
    have hcharge : (T.card : ℝ) - (O.card : ℝ) ≤ 0 := sub_nonpos.mpr hCast
    have hprod := mul_nonpos_of_nonpos_of_nonneg hcharge
      (by linarith [hpos, hδ] : 0 ≤ ξ i)
    linarith
  · have hO := remaining_card_bounds hmod A i c hc
    have hT := remaining_card_bounds hmod A j g hg
    have hKhiNat : T.card ≤ O.card + 2 := by
      dsimp [O, T]
      omega
    have hKloNat : O.card ≤ T.card + 2 := by
      dsimp [O, T]
      omega
    have hKhi : (T.card : ℝ) - (O.card : ℝ) ≤ 2 := by
      have h : (T.card : ℝ) ≤ (O.card : ℝ) + 2 := by
        exact_mod_cast hKhiNat
      linarith
    have hKlo : -2 ≤ (T.card : ℝ) - (O.card : ℝ) := by
      have h : (O.card : ℝ) ≤ (T.card : ℝ) + 2 := by
        exact_mod_cast hKloNat
      linarith
    have hξlo : -δ ≤ ξ i := by linarith
    have hξhi : ξ i ≤ δ := by linarith
    by_cases hk : 0 ≤ (T.card : ℝ) - (O.card : ℝ)
    · have hmul := mul_le_mul_of_nonneg_left hξhi hk
      have hmul2 := mul_le_mul_of_nonneg_right hKhi hδ
      dsimp [T, O] at *
      nlinarith
    · have hknon : (T.card : ℝ) - (O.card : ℝ) ≤ 0 := le_of_lt (lt_of_not_ge hk)
      have hmul := mul_le_mul_of_nonpos_left hξlo hknon
      have hmul2 := mul_le_mul_of_nonneg_right hKlo hδ
      dsimp [T, O] at *
      nlinarith

end FairDivision.FE
