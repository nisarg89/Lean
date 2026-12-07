import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZReferenceFloor

/-!
# Quantitative anchor side of the HZ reference-price comparison

Once the common reference price exceeds one, an anchor can buy `1/r`
reference quantity and fill the remainder with a free good. The caller
supplies that explicit budget-feasible benchmark; constructing it from the
named price group and global zero-price good is the next market bridge.
Summing approximate best responses gives the raw inequality behind the
source paper's `aL-O(ε)` reference lower bound.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- If every anchor can attain utility `1/r`, the reference group supply
bounds its common price from below in a division-free form. The theorem
states exactly what the anchor calculation gives before the named market's
anchor/supply ratio and an upper price cap are substituted. -/
theorem hzReferenceAnchor_lower_raw {A : ℕ}
    (ε r : ℝ) (hr : 0 < r)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I G : Finset (Fin A))
    (hindicator : ∀ i ∈ I, crossValue u x i i = bundleMass x G i)
    (hbenchmark : ∀ i ∈ I, ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
        (∑ g : Fin A, y g * u i g) = 1 / r) :
    (I.card : ℝ) ≤ r * ((G.card : ℝ) + (I.card : ℝ) * ε) := by
  classical
  rcases hHZ with ⟨hx, _, _, _, hbest, _⟩
  have hrow (i : Fin A) (hi : i ∈ I) :
      1 / r - ε ≤ bundleMass x G i := by
    obtain ⟨y, hy, hvalue⟩ := hbenchmark i hi
    have h := hbest i y hy
    rw [hvalue, hindicator i hi] at h
    linarith
  have hsum :
      (I.card : ℝ) * (1 / r - ε) ≤
        ∑ i ∈ I, bundleMass x G i := by
    calc
      (I.card : ℝ) * (1 / r - ε) =
          ∑ _i ∈ I, (1 / r - ε) := by simp; ring
      _ ≤ ∑ i ∈ I, bundleMass x G i := by
        apply Finset.sum_le_sum
        intro i hi
        exact hrow i hi
  have htotal := groupBundleMass_le_supply x hx I G
  have hmul := mul_le_mul_of_nonneg_left (hsum.trans htotal) (le_of_lt hr)
  have hrne : r ≠ 0 := ne_of_gt hr
  have hrewrite :
      r * ((I.card : ℝ) * (1 / r - ε)) =
        (I.card : ℝ) - r * (I.card : ℝ) * ε := by
    field_simp [hrne] <;> ring
  rw [hrewrite] at hmul
  nlinarith

/-- Construct the anchor's `1/r` utility benchmark from one priced
reference good and one free good. The free good is outside the reference
group because the common reference price exceeds one. -/
theorem hzReferenceAnchor_budgetBenchmark {A : ℕ}
    (r : ℝ) (hr : 1 < r)
    (u : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (I G : Finset (Fin A)) (hG : G.Nonempty)
    (hprice : ∀ g ∈ G, p g = r)
    (hfree : ∃ z : Fin A, p z = 0)
    (hindicator : ∀ i ∈ I, ∀ g : Fin A,
      u i g = if g ∈ G then 1 else 0) :
    ∀ i ∈ I, ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
        (∑ g : Fin A, y g * u i g) = 1 / r := by
  classical
  obtain ⟨g, hg⟩ := hG
  obtain ⟨z, hz⟩ := hfree
  have hznot : z ∉ G := by
    intro hzg
    have hzgprice := hprice z hzg
    linarith
  have hr0 : 0 < r := by linarith
  have hfrac0 : 0 ≤ 1 / r := le_of_lt (one_div_pos.mpr hr0)
  have hfrac1 : 1 / r ≤ 1 :=
    (div_le_iff₀ hr0).mpr (by nlinarith)
  have hrest : 0 ≤ 1 - 1 / r := by linarith
  have hrr : r * (1 / r) = 1 := by
    field_simp [ne_of_gt hr0]
  let y : Fin A → ℝ := fun h =>
    (if h = g then 1 / r else 0) +
      (if h = z then 1 - 1 / r else 0)
  have hy : IsHZBudgetBundle p y := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      dsimp [y]
      apply add_nonneg
      · split_ifs <;> positivity
      · split_ifs <;> linarith
    · simp [y, Finset.sum_add_distrib]
    · have hcost :
          (∑ h : Fin A, p h * y h) =
            p g * (1 / r) + p z * (1 - 1 / r) := by
        simp [y, mul_add, Finset.sum_add_distrib]
      rw [hcost, hprice g hg, hz]
      nlinarith
  intro i hi
  refine ⟨y, hy, ?_⟩
  have hvalue :
      (∑ h : Fin A, y h * u i h) =
        (1 / r) * u i g + (1 - 1 / r) * u i z := by
    simp [y, add_mul, Finset.sum_add_distrib]
  rw [hvalue, hindicator i hi g, hindicator i hi z]
  simp [hg, hznot]

end FairDivision.FE.Hardness
