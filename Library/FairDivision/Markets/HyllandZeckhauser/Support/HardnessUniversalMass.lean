import FairDivision.Markets.HyllandZeckhauser.Support.HardnessGroupAveraging

/-!
# Universal-good mass from the added reference population

Each added reference agent values exactly the universally desirable
goods. Their envy inequalities and the total supply of those goods
bound every bundle's universal-good mass by `θ+e`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Mass of a chosen set of goods in one matching-market bundle. -/
def bundleMass {A : ℕ}
    (x : Fin A → Fin A → ℝ) (U : Finset (Fin A))
    (j : Fin A) : ℝ :=
  ∑ g ∈ U, x j g

/-- The total mass of a good set received by any subset of agents cannot
exceed its unit-supply cardinality. -/
theorem groupBundleMass_le_supply {A : ℕ}
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (S U : Finset (Fin A)) :
    (∑ r ∈ S, bundleMass x U r) ≤ (U.card : ℝ) := by
  calc
    (∑ r ∈ S, bundleMass x U r) =
        ∑ g ∈ U, ∑ r ∈ S, x r g := by
      simp only [bundleMass]
      rw [Finset.sum_comm]
    _ ≤ ∑ _g ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro g _
      calc
        (∑ r ∈ S, x r g) ≤ ∑ r : Fin A, x r g := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.subset_univ S
          · intro r _ _
            exact hx.1 r g
        _ = 1 := hx.2.2 g
    _ = (U.card : ℝ) := by simp

/-- The exact universal-good mass estimate at the start of the
manuscript's robust-hardness utility-gap argument. -/
theorem bundleMass_le_theta_add_envy_of_references {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e θ : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (S U : Finset (Fin A)) (hS : S.Nonempty)
    (hreference : ∀ r ∈ S, ∀ j, crossValue w x r j = bundleMass x U j)
    (hsupply : (U.card : ℝ) ≤ (S.card : ℝ) * θ)
    (j : Fin A) :
    bundleMass x U j ≤ θ + e := by
  have henvy :
      (∑ r ∈ S, bundleMass x U j) ≤
        ∑ r ∈ S, (bundleMass x U r + e) := by
    apply Finset.sum_le_sum
    intro r hr
    have h := hEF r j
    rw [hreference r hr j, hreference r hr r] at h
    linarith
  have hsum :
      (S.card : ℝ) * bundleMass x U j ≤
        (∑ r ∈ S, bundleMass x U r) + (S.card : ℝ) * e := by
    simpa only [Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib] using henvy
  have htotal := groupBundleMass_le_supply x hx S U
  have hcard : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr hS
  nlinarith

end FairDivision.FE.Hardness
