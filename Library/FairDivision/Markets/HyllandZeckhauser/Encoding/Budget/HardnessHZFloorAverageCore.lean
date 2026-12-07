import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZSlackPurchases
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessExpandedStageBundle

/-!
# Finite floor-population averaging for the HZ decoder

This is the quantitative mass calculation in Panageas et al., Lemma 4.20,
Claim 1, before substituting the actual threshold-market floor population.
All estimates are division-free. In particular, the positive reference and
zero-utility mass margins are explicit numerical premises, so the paper's
hidden `O_a` constants do not enter a Lean endpoint.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Reference-group expenditure by one buyer is bounded by her total
budget when all reference goods have one common nonnegative price. -/
theorem hzReferenceMass_mul_price_le_spending {A : ℕ}
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (p : Fin A → ℝ) (hp : ∀ g, 0 ≤ p g)
    (R : Finset (Fin A)) (r : ℝ)
    (hprice : ∀ g ∈ R, p g = r) (i : Fin A) :
    r * bundleMass x R i ≤ matchingSpending p x i := by
  classical
  calc
    r * bundleMass x R i = ∑ g ∈ R, x i g * p g := by
      rw [bundleMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [hprice g hg]
      ring
    _ ≤ ∑ g : Fin A, x i g * p g := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ R
      · intro g _ _
        exact mul_nonneg (hx.1 i g) (hp g)
    _ = matchingSpending p x i := rfl

/-- Sum the preceding budget inequality over the floor population. -/
theorem hzPopulationReferenceMass_mul_price_le_budgets {A : ℕ}
    (ε r : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I R : Finset (Fin A))
    (hprice : ∀ g ∈ R, p g = r) :
    r * (∑ i ∈ I, bundleMass x R i) ≤
      (I.card : ℝ) * (1 + ε) := by
  classical
  calc
    r * (∑ i ∈ I, bundleMass x R i) =
        ∑ i ∈ I, r * bundleMass x R i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ I, matchingSpending p x i := by
      apply Finset.sum_le_sum
      intro i _
      exact hzReferenceMass_mul_price_le_spending x hHZ.1 p
        hHZ.2.1 R r hprice i
    _ ≤ ∑ _i ∈ I, (1 + ε) := by
      apply Finset.sum_le_sum
      intro i _
      exact hHZ.2.2.2.1 i
    _ = (I.card : ℝ) * (1 + ε) := by simp [mul_add]

/-- A unit-valued reference good priced above one, mixed with any
free good of nonnegative utility, gives every floor buyer a feasible
utility benchmark of at least `1/r`. The filler may itself have positive
utility, so the inequality is the correct general statement. -/
theorem hzUnitReference_budgetBenchmark_lower {A : ℕ}
    (r : ℝ) (hr : 1 < r)
    (u : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (I R : Finset (Fin A)) (hR : R.Nonempty)
    (hprice : ∀ g ∈ R, p g = r)
    (hfree : ∃ z : Fin A, p z = 0)
    (hvalue : ∀ i ∈ I, ∀ g ∈ R, u i g = 1)
    (hnonneg : ∀ i ∈ I, ∀ g : Fin A, 0 ≤ u i g) :
    ∀ i ∈ I, ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
        1 / r ≤ ∑ g : Fin A, y g * u i g := by
  classical
  obtain ⟨g, hg⟩ := hR
  obtain ⟨z, hz⟩ := hfree
  have hr0 : 0 < r := by linarith
  have hfrac0 : 0 ≤ 1 / r := le_of_lt (one_div_pos.mpr hr0)
  have hfrac1 : 1 / r ≤ 1 :=
    (div_le_iff₀ hr0).mpr (by nlinarith)
  have hrest : 0 ≤ 1 - 1 / r := by linarith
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
      have hrr : r * (1 / r) = 1 := by
        field_simp [ne_of_gt hr0]
      nlinarith
  intro i hi
  refine ⟨y, hy, ?_⟩
  have hvalue' :
      (∑ h : Fin A, y h * u i h) =
        (1 / r) * u i g + (1 - 1 / r) * u i z := by
    simp [y, add_mul, Finset.sum_add_distrib]
  rw [hvalue i hi g hg] at hvalue'
  have hnonnegTerm := mul_nonneg hrest (hnonneg i hi z)
  rw [hvalue']
  nlinarith

/-- A near-best floor population must receive reference quantity when
its alternative target supply cannot cover the benchmark utility. `T`
is the combined low/middle set. The pointwise value domination is exactly
the existing class-(i) promise; the benchmark will be supplied by one
reference good and one free filler good in the named market. -/
theorem hzFloorAverage_referenceMass_lower {A : ℕ}
    (ε r θ δR : ℝ) (hr : 0 < r)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I R T : Finset (Fin A)) (hI : I.Nonempty)
    (hvalue : ∀ i ∈ I, ∀ g : Fin A,
      u i g ≤ (if g ∈ R then (1 : ℝ) else 0) +
        (if g ∈ T then (1 : ℝ) else 0))
    (hbenchmark : ∀ i ∈ I, ∃ y : Fin A → ℝ,
      IsHZBudgetBundle p y ∧
        1 / r ≤ (∑ g : Fin A, y g * u i g))
    (hsupply : (T.card : ℝ) ≤ (I.card : ℝ) * θ)
    (hmargin : r * (δR + ε + θ) ≤ 1) :
    δR * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x R i := by
  classical
  have hx := hHZ.1
  have hF : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hrow (i : Fin A) (hi : i ∈ I) :
      1 / r - ε ≤ bundleMass x R i + bundleMass x T i := by
    obtain ⟨y, hy, hval⟩ := hbenchmark i hi
    have hbest := hHZ.2.2.2.2.1 i y hy
    have hupper : crossValue u x i i ≤
        bundleMass x R i + bundleMass x T i := by
      unfold crossValue
      calc
        (∑ g : Fin A, x i g * u i g) ≤
            ∑ g : Fin A, x i g *
              ((if g ∈ R then (1 : ℝ) else 0) +
                (if g ∈ T then (1 : ℝ) else 0)) := by
                  apply Finset.sum_le_sum
                  intro g _
                  exact mul_le_mul_of_nonneg_left (hvalue i hi g) (hx.1 i g)
        _ = bundleMass x R i + bundleMass x T i := by
          simp only [mul_add, Finset.sum_add_distrib,
            sum_indicator_eq_bundleMass]
    linarith
  have hsum :
      (I.card : ℝ) * (1 / r - ε) ≤
        (∑ i ∈ I, bundleMass x R i) +
          (∑ i ∈ I, bundleMass x T i) := by
    calc
      (I.card : ℝ) * (1 / r - ε) =
          ∑ _i ∈ I, (1 / r - ε) := by simp; ring
      _ ≤ ∑ i ∈ I, (bundleMass x R i + bundleMass x T i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact hrow i hi
      _ = _ := Finset.sum_add_distrib
  have htarget := groupBundleMass_le_supply x hx I T
  have htargetCap : (∑ i ∈ I, bundleMass x T i) ≤
      (I.card : ℝ) * θ := htarget.trans hsupply
  have hmargin' : δR + ε + θ ≤ 1 / r := by
    apply (le_div_iff₀ hr).2
    nlinarith [hmargin]
  have hweighted := mul_le_mul_of_nonneg_left hmargin' hF
  nlinarith

/-- The complement of the union of two named good groups, together
with those groups, covers each unit-mass row. Overlap between the groups
is harmless: it only strengthens the upper cover inequality. -/
theorem hzComplementMass_cover {A : ℕ}
    (x : Fin A → Fin A → ℝ) (hx : IsMatchingFractional x)
    (R T : Finset (Fin A)) (i : Fin A) :
    1 ≤ bundleMass x (Finset.univ \ (R ∪ T)) i +
      bundleMass x T i + bundleMass x R i := by
  classical
  let Z : Finset (Fin A) := Finset.univ \ (R ∪ T)
  have hpoint (g : Fin A) :
      x i g ≤ (if g ∈ Z then x i g else 0) +
        (if g ∈ T then x i g else 0) +
          (if g ∈ R then x i g else 0) := by
    by_cases hR : g ∈ R
    · by_cases hT : g ∈ T <;> by_cases hz : g ∈ Z <;>
        simp [hR, hT, hz] <;> nlinarith [hx.1 i g]
    · by_cases hT : g ∈ T
      · by_cases hz : g ∈ Z <;>
          simp [hR, hT, hz] <;> nlinarith [hx.1 i g]
      · have hz : g ∈ Z := by simp [Z, hR, hT]
        simp [hR, hT, hz]
  have hsum : (∑ g : Fin A, x i g) ≤
      ∑ g : Fin A, ((if g ∈ Z then x i g else 0) +
        (if g ∈ T then x i g else 0) +
          (if g ∈ R then x i g else 0)) := by
    apply Finset.sum_le_sum
    intro g _
    exact hpoint g
  rw [hx.2.1 i] at hsum
  have hIndicator (U : Finset (Fin A)) :
      (∑ g : Fin A, if g ∈ U then x i g else 0) = bundleMass x U i := by
    simpa only [mul_ite, mul_one, mul_zero] using
      sum_indicator_eq_bundleMass x U i
  simpa only [Finset.sum_add_distrib, hIndicator, Z] using hsum

/-- Supply of low/middle targets, the floor buyers' spending cap on
reference goods, and their unit row mass leave positive average mass on
zero-utility goods. `hpartition` is the exact four-group row identity; the
named-market wrapper obtains it by taking `Z` to be the complement of the
floor buyer's three approved groups. The numerical margin is kept
multiplicative, so no hidden small-error division appears. -/
theorem hzFloorAverage_zeroMass_lower {A : ℕ}
    (ε r θ δZ : ℝ) (hr : 0 < r)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I R T Z : Finset (Fin A))
    (hprice : ∀ g ∈ R, p g = r)
    (hpartition : ∀ i ∈ I,
      1 ≤ bundleMass x Z i + bundleMass x T i + bundleMass x R i)
    (hsupply : (T.card : ℝ) ≤ (I.card : ℝ) * θ)
    (hmargin : r * (δZ + θ) + 1 + ε ≤ r) :
    δZ * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x Z i := by
  classical
  let F : ℝ := I.card
  let Zm : ℝ := ∑ i ∈ I, bundleMass x Z i
  let Tm : ℝ := ∑ i ∈ I, bundleMass x T i
  let Rm : ℝ := ∑ i ∈ I, bundleMass x R i
  have hpart : F ≤ Zm + Tm + Rm := by
    have hsum :
        (∑ _i ∈ I, (1 : ℝ)) ≤
          ∑ i ∈ I, (bundleMass x Z i + bundleMass x T i +
            bundleMass x R i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hpartition i hi
    simpa only [Zm, Tm, Rm, F, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one] using hsum
  have hT : Tm ≤ F * θ :=
    (groupBundleMass_le_supply x hHZ.1 I T).trans hsupply
  have hR : r * Rm ≤ F * (1 + ε) :=
    hzPopulationReferenceMass_mul_price_le_budgets ε r u x p
      hHZ I R hprice
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hmarginF := mul_le_mul_of_nonneg_right hmargin hF
  have hpartR := mul_le_mul_of_nonneg_left hpart (le_of_lt hr)
  have hTR := mul_le_mul_of_nonneg_left hT (le_of_lt hr)
  have hgoal : (δZ * F) * r ≤ Zm * r := by
    nlinarith [hmarginF, hpartR, hTR, hR]
  exact le_of_mul_le_mul_right hgoal hr

/-- Positive average reference and zero-utility mass turn the compiled
`2ε` population-slack bound into the two exact dual-error estimates needed
for the floor target prices. The zero set may contain arbitrarily priced
goods: nonnegative prices make their reduced slack at least `μ`. -/
theorem hzFloorAverage_dualError_bounds {A : ℕ}
    (ε δR δZ r : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I R Z : Finset (Fin A)) (hI : I.Nonempty)
    (hR : R.Nonempty)
    (hprice : ∀ g ∈ R, p g = r)
    (hreference : ∀ i ∈ I, ∀ g ∈ R, u i g = 1)
    (hzero : ∀ i ∈ I, ∀ g ∈ Z, u i g = 0)
    (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hRmass : δR * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x R i)
    (hZmass : δZ * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x Z i) :
    δZ * μ ≤ 2 * ε ∧
      δR * (β * r + μ - 1) ≤ 2 * ε := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨hβ, _, hμ, hgoods, _⟩ := hdual i₀ hi₀
  have hRnonneg : 0 ≤ β * r + μ - 1 := by
    obtain ⟨gR, hgR⟩ := hR
    have h := hgoods gR
    rw [hreference i₀ hi₀ gR hgR, hprice gR hgR] at h
    linarith
  have hzeroSlack : ∀ i ∈ I, ∀ g ∈ Z,
      μ ≤ β * p g + μ - u i g := by
    intro i hi g hg
    rw [hzero i hi g hg]
    have hp := mul_nonneg hβ (hHZ.2.1 g)
    linarith
  have hrefSlack : ∀ i ∈ I, ∀ g ∈ R,
      β * r + μ - 1 ≤ β * p g + μ - u i g := by
    intro i hi g hg
    rw [hreference i hi g hg, hprice g hg]
  have hZ := hzPopulationMass_mul_slack_le_twoError ε μ hε
    u x p hHZ I Z β μ hdual hzeroSlack
  have hR := hzPopulationMass_mul_slack_le_twoError ε
    (β * r + μ - 1) hε u x p hHZ I R β μ hdual hrefSlack
  have hFpos : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hZmul := mul_le_mul_of_nonneg_left hZmass hμ
  have hRmul := mul_le_mul_of_nonneg_left hRmass hRnonneg
  constructor
  · have hbound : (δZ * μ) * (I.card : ℝ) ≤
        (2 * ε) * (I.card : ℝ) := by nlinarith [hZmul, hZ]
    exact le_of_mul_le_mul_right hbound hFpos
  · have hbound :
        (δR * (β * r + μ - 1)) * (I.card : ℝ) ≤
          (2 * ε) * (I.card : ℝ) := by nlinarith [hRmul, hR]
    exact le_of_mul_le_mul_right hbound hFpos

/-- Fixed explicit margins sufficient for Claim 1 at `a=1/2`.
The manuscript leaves these constants inside `O_a(ε)`; this corollary
exposes `12ε` and `16ε` once the named population's `1/6` zero-mass and
`1/8` reference-mass lower bounds have been established. -/
theorem hzFloorAverage_dualError_explicit {A : ℕ}
    (ε r : ℝ) (hε : 0 ≤ ε)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I R Z : Finset (Fin A)) (hI : I.Nonempty) (hR : R.Nonempty)
    (hprice : ∀ g ∈ R, p g = r)
    (hreference : ∀ i ∈ I, ∀ g ∈ R, u i g = 1)
    (hzero : ∀ i ∈ I, ∀ g ∈ Z, u i g = 0)
    (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hRmass : (1 / 8 : ℝ) * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x R i)
    (hZmass : (1 / 6 : ℝ) * (I.card : ℝ) ≤
      ∑ i ∈ I, bundleMass x Z i) :
    μ ≤ 12 * ε ∧ β * r + μ - 1 ≤ 16 * ε := by
  have h := hzFloorAverage_dualError_bounds ε (1 / 8) (1 / 6) r hε
    u x p hHZ I R Z hI hR hprice hreference hzero β μ hdual
    hRmass hZmass
  constructor <;> nlinarith [h.1, h.2]

end FairDivision.FE.Hardness
