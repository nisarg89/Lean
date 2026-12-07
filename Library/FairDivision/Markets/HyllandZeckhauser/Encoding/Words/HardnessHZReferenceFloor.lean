import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessUniversalMass

/-!
# First reference-price floor in the quantitative HZ decoder

This is the first anchor calculation in source Lemma 4.19/Claim 1 of
Lemma 4.20. If reference goods with common price `r ≤ 1` are affordable,
identical reference anchors demand almost one unit each. Their prescribed
supply/population ratio then forces `r > 1` for error below one third.
The stronger quantitative bound near the nominal reference price remains
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Uniformly cheap reference goods are incompatible with a reference
population whose good supply is at most two thirds of its size. The
valuation-table identity is kept explicit so the theorem applies to the
named floor and upper reference groups after reindexing. -/
theorem hzReferencePrice_gt_one_of_anchors {A : ℕ}
    (ε r : ℝ) (hε : ε < 1 / 3)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I G : Finset (Fin A)) (hI : I.Nonempty) (hG : G.Nonempty)
    (hprice : ∀ g ∈ G, p g = r)
    (hindicator : ∀ i ∈ I, crossValue u x i i = bundleMass x G i)
    (hvalue : ∀ i ∈ I, ∀ g ∈ G, u i g = 1)
    (hsupply : (G.card : ℝ) ≤ (I.card : ℝ) * (2 / 3 : ℝ)) :
    1 < r := by
  classical
  rcases hHZ with ⟨hx, _, _, _, hbest, _⟩
  by_contra hnot
  have hr : r ≤ 1 := le_of_not_gt hnot
  obtain ⟨g, hg⟩ := hG
  let y : Fin A → ℝ := fun h => if h = g then 1 else 0
  have hy : IsHZBudgetBundle p y := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      dsimp [y]
      split_ifs <;> norm_num
    · simp [y]
    · simpa [y, hprice g hg] using hr
  have hanchor (i : Fin A) (hi : i ∈ I) :
      1 - ε ≤ bundleMass x G i := by
    have hopt := hbest i y hy
    have hunit : (∑ h : Fin A, y h * u i h) = 1 := by
      simp [y, hvalue i hi g hg]
    rw [hunit, hindicator i hi] at hopt
    linarith
  have hsum :
      (I.card : ℝ) * (1 - ε) ≤ ∑ i ∈ I, bundleMass x G i := by
    calc
      (I.card : ℝ) * (1 - ε) = ∑ _i ∈ I, (1 - ε) := by simp; ring
      _ ≤ ∑ i ∈ I, bundleMass x G i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hanchor i hi
  have htotal := groupBundleMass_le_supply x hx I G
  have hcard : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr hI
  have hgap : 0 < ((1 / 3 : ℝ) - ε) * (I.card : ℝ) :=
    mul_pos (sub_pos.mpr hε) hcard
  nlinarith

end FairDivision.FE.Hardness
