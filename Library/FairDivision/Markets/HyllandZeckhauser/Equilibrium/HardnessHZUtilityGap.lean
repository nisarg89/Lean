import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandAttainment
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZReferenceAnchorLower
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedStageBundle

/-!
# Reference anchor floor and the uniform HZ utility gap

These are bounded generic parts of source Lemma 4.19. The anchor theorem
turns the already proved two-thirds supply ratio into a concrete reference
price floor `r ≥ 4/3` when the equilibrium error is at most `1/12`.
The utility-gap theorem says that if every utility-one good costs at least
`1+d`, then every feasible buyer bundle has utility at most
`1-(1-a)d/(1+d)`. The missing market-specific step is to prove this price
floor for all utility-one groups, including middle and high target goods.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A reference anchor population with at most two goods per three anchors
forces a uniform price floor. This uses only the source's indicator anchor
rows, exact column clearing, approximate demand, and a zero-price filler. -/
theorem hzReferencePrice_ge_fourThird_of_anchors {A : ℕ}
    (ε r : ℝ) (hε : ε ≤ 1 / 12)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I G : Finset (Fin A)) (hI : I.Nonempty) (hG : G.Nonempty)
    (hprice : ∀ g ∈ G, p g = r)
    (hindicator : ∀ i ∈ I, ∀ g : Fin A,
      u i g = if g ∈ G then 1 else 0)
    (hratio : 3 * G.card ≤ 2 * I.card) :
    (4 / 3 : ℝ) ≤ r := by
  classical
  have hcross (i : Fin A) (hi : i ∈ I) :
      crossValue u x i i = bundleMass x G i := by
    change (∑ g : Fin A, x i g * u i g) = bundleMass x G i
    simpa only [hindicator i hi] using sum_indicator_eq_bundleMass x G i
  have hvalue (i : Fin A) (hi : i ∈ I) (g : Fin A) (hg : g ∈ G) :
      u i g = 1 := by simp [hindicator i hi g, hg]
  have hIpos : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr hI
  have hratioR : 3 * (G.card : ℝ) ≤ 2 * (I.card : ℝ) := by
    exact_mod_cast hratio
  have hsupply : (G.card : ℝ) ≤ (I.card : ℝ) * (2 / 3 : ℝ) := by
    nlinarith
  have hr : 1 < r :=
    hzReferencePrice_gt_one_of_anchors ε r (by linarith)
      u x p hHZ I G hI hG hprice hcross hvalue hsupply
  have hbenchmark := hzReferenceAnchor_budgetBenchmark
    r hr u p I G hG hprice hHZ.2.2.1 hindicator
  have hraw := hzReferenceAnchor_lower_raw
    ε r (by linarith) u x p hHZ I G hcross hbenchmark
  have hsmall : (G.card : ℝ) + (I.card : ℝ) * ε ≤
      (3 / 4 : ℝ) * (I.card : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hε) (le_of_lt hIpos)]
  have hmul := mul_le_mul_of_nonneg_left hsmall (le_of_lt (by linarith : 0 < r))
  have htotal : (I.card : ℝ) ≤ r * ((3 / 4 : ℝ) * (I.card : ℝ)) :=
    hraw.trans hmul
  by_contra hnot
  have hrlt : r < (4 / 3 : ℝ) := lt_of_not_ge hnot
  have hpositive : 0 < ((4 / 3 : ℝ) - r) * (I.card : ℝ) :=
    mul_pos (sub_pos.mpr hrlt) hIpos
  nlinarith

/-- Any utility-one goods priced above `1+d` create the explicit uniform
utility gap of source Lemma 4.19. Other goods need utility at most `a`;
nonnegative prices prevent them from subsidizing the expensive goods. -/
theorem hzBudgetBundle_utility_le_of_onePriceFloor {A : ℕ}
    (a d : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hd : 0 < d)
    (u p y : Fin A → ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hprice : ∀ g, u g = 1 → 1 + d ≤ p g)
    (hother : ∀ g, u g ≠ 1 → u g ≤ a)
    (hy : IsHZBudgetBundle p y) :
    (∑ g : Fin A, y g * u g) ≤
      1 - (1 - a) * d / (1 + d) := by
  classical
  let highMass : Fin A → ℝ := fun g => if u g = 1 then y g else 0
  have hpriceTerm (g : Fin A) :
      (1 + d) * highMass g ≤ p g * y g := by
    by_cases h : u g = 1
    · simpa [highMass, h] using
        (mul_le_mul_of_nonneg_right (hprice g h) (hy.1 g))
    · have hnonneg := mul_nonneg (hp g) (hy.1 g)
      simpa [highMass, h] using hnonneg
  have hmassPrice : (1 + d) * (∑ g : Fin A, highMass g) ≤ 1 := by
    calc
      (1 + d) * (∑ g : Fin A, highMass g) =
          ∑ g : Fin A, (1 + d) * highMass g := by
            rw [Finset.mul_sum]
      _ ≤ ∑ g : Fin A, p g * y g := by
        apply Finset.sum_le_sum
        intro g _
        exact hpriceTerm g
      _ ≤ 1 := hy.2.2
  have hden : 0 < 1 + d := by linarith
  have hhighMass : (∑ g : Fin A, highMass g) ≤ 1 / (1 + d) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hmassPrice]
  have hutilityTerm (g : Fin A) :
      y g * u g ≤ a * y g + (1 - a) * highMass g := by
    by_cases h : u g = 1
    · simp [highMass, h] <;> nlinarith
    · have hu := mul_le_mul_of_nonneg_left (hother g h) (hy.1 g)
      simp [highMass, h]
      nlinarith
  have hutility : (∑ g : Fin A, y g * u g) ≤
      a * (∑ g : Fin A, y g) +
        (1 - a) * (∑ g : Fin A, highMass g) := by
    calc
      (∑ g : Fin A, y g * u g) ≤
          ∑ g : Fin A, (a * y g + (1 - a) * highMass g) := by
            apply Finset.sum_le_sum
            intro g _
            exact hutilityTerm g
      _ = a * (∑ g : Fin A, y g) +
            (1 - a) * (∑ g : Fin A, highMass g) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hy.2.1] at hutility
  have hweight : 0 ≤ 1 - a := sub_nonneg.mpr ha1.le
  have hmul := mul_le_mul_of_nonneg_left hhighMass hweight
  have hidentity : a + (1 - a) * (1 / (1 + d)) =
      1 - (1 - a) * d / (1 + d) := by
    field_simp [ne_of_gt hden]
    ring
  calc
    (∑ g : Fin A, y g * u g) ≤
        a + (1 - a) * (∑ g : Fin A, highMass g) := by
          simpa using hutility
    _ ≤ a + (1 - a) * (1 / (1 + d)) := by linarith
    _ = 1 - (1 - a) * d / (1 + d) := hidentity

/-- The previous bound becomes the exact demand-value gap needed to force
a positive budget multiplier. The remaining market obligation is the
uniform price floor on utility-one groups. -/
theorem hzDemandDual_utilityGap_of_onePriceFloor {A : ℕ}
    (a d : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hd : 0 < d)
    (u p : Fin A → ℝ) (β μ : ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hprice : ∀ g, u g = 1 → 1 + d ≤ p g)
    (hother : ∀ g, u g ≠ 1 → u g ≤ a)
    (hdual : IsHZDemandDualOptimal u p β μ) :
    β + μ ≤ 1 - (1 - a) * d / (1 + d) := by
  obtain ⟨_, _, _, _, y, hy, hvalue⟩ := hdual
  rw [← hvalue]
  exact hzBudgetBundle_utility_le_of_onePriceFloor
    a d ha0 ha1 hd u p y hp hprice hother hy

end FairDivision.FE.Hardness
