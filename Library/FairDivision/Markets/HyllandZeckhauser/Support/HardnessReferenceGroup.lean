import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalMass

/-!
# Source reference-group utility bound in the expanded market

The source instance promises that each reference group's good supply is
at most two thirds of its population. After replication, its agents
also value the universal goods. Averaging approximate envy and the
universal-good mass bound gives the paper's `2/3+θ+2e` estimate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The paper's reference-group estimate, stated with the exact source
supply and valuation premises that the expanded-market construction
must supply. -/
theorem referenceGroup_crossValue_bound {A : ℕ}
    (w x : Fin A → Fin A → ℝ) (e θ : ℝ)
    (hx : IsMatchingFractional x) (hEF : AdditiveEF e w x)
    (S G U : Finset (Fin A)) (hS : S.Nonempty)
    (i j : Fin A)
    (hrows : ∀ r ∈ S, ∀ g, w i g = w r g)
    (hvalue : ∀ r ∈ S,
      crossValue w x r r = bundleMass x G r + bundleMass x U r)
    (hG : (G.card : ℝ) ≤ (S.card : ℝ) * (2 / 3 : ℝ))
    (hU : ∀ r ∈ S, bundleMass x U r ≤ θ + e) :
    crossValue w x i j ≤ 2 / 3 + θ + 2 * e := by
  have hgroup := groupBundleMass_le_supply x hx S G
  have huniversal :
      (∑ r ∈ S, bundleMass x U r) ≤ (S.card : ℝ) * (θ + e) := by
    calc
      (∑ r ∈ S, bundleMass x U r) ≤
          ∑ _r ∈ S, (θ + e) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hU r hr
      _ = (S.card : ℝ) * (θ + e) := by simp [mul_add]
  have hown :
      (∑ r ∈ S, crossValue w x r r) =
        (∑ r ∈ S, bundleMass x G r) +
          (∑ r ∈ S, bundleMass x U r) := by
    calc
      (∑ r ∈ S, crossValue w x r r) =
          ∑ r ∈ S, (bundleMass x G r + bundleMass x U r) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact hvalue r hr
      _ = _ := Finset.sum_add_distrib
  have htotal :
      (∑ r ∈ S, crossValue w x r r) ≤
        (S.card : ℝ) * (2 / 3 + θ + e) := by
    rw [hown]
    nlinarith
  have h := identicalGroup_crossValue_le w x e (2 / 3 + θ + e)
    hEF S hS i j hrows htotal
  linarith

end FairDivision.FE.Hardness
