import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Identical-good price reduction for restricted approximate HZ equilibria

Suppose every good is assigned a representative with the same utility column
and the new price of each good is its representative's old price. If these
new prices weakly decrease, an approximate restricted HZ equilibrium remains
one. The key demand argument pushes a hypothetical new-price bundle onto the
representatives. This is the finite core of the cited group-minimum price
lemma, independent of the threshold-market tags.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Aggregate a buyer's bundle onto selected representative goods. -/
noncomputable def hzPushBundle {A : ℕ} (rep : Fin A → Fin A)
    (y : Fin A → ℝ) (h : Fin A) : ℝ := by
  classical
  exact ∑ g : Fin A, if h = rep g then y g else 0

/-- Finite-sum change of variables for bundle aggregation. -/
theorem hzPushBundle_weighted {A : ℕ} (rep : Fin A → Fin A)
    (y f : Fin A → ℝ) :
    (∑ h : Fin A, hzPushBundle rep y h * f h) =
      ∑ g : Fin A, y g * f (rep g) := by
  classical
  calc
    (∑ h : Fin A, hzPushBundle rep y h * f h) =
        ∑ h : Fin A, ∑ g : Fin A,
          if h = rep g then y g * f h else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      simp only [hzPushBundle, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> ring
    _ = ∑ g : Fin A, ∑ h : Fin A,
          if h = rep g then y g * f h else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ g : Fin A, y g * f (rep g) := by
      apply Finset.sum_congr rfl
      intro g _
      simp

/-- Representative aggregation preserves unit bundle mass. -/
theorem hzPushBundle_mass {A : ℕ} (rep : Fin A → Fin A)
    (y : Fin A → ℝ) :
    (∑ h : Fin A, hzPushBundle rep y h) = ∑ g : Fin A, y g := by
  simpa only [mul_one] using
    hzPushBundle_weighted rep y (fun _ => (1 : ℝ))

/-- Representative aggregation preserves nonnegative quantities. -/
theorem hzPushBundle_nonneg {A : ℕ} (rep : Fin A → Fin A)
    (y : Fin A → ℝ) (hy : ∀ g, 0 ≤ y g) (h : Fin A) :
    0 ≤ hzPushBundle rep y h := by
  classical
  unfold hzPushBundle
  apply Finset.sum_nonneg
  intro g _
  split_ifs <;> simp [hy g]

/-- Every new-price budget bundle can be purchased at old prices after
aggregating it onto representatives. -/
theorem hzPushBundle_budget {A : ℕ} (p p' : Fin A → ℝ)
    (rep : Fin A → Fin A) (y : Fin A → ℝ)
    (hprice : ∀ g, p' g = p (rep g))
    (hy : IsHZBudgetBundle p' y) :
    IsHZBudgetBundle p (hzPushBundle rep y) := by
  rcases hy with ⟨hynonneg, hymass, hycost⟩
  refine ⟨hzPushBundle_nonneg rep y hynonneg, ?_, ?_⟩
  · exact (hzPushBundle_mass rep y).trans hymass
  · calc
      (∑ h : Fin A, p h * hzPushBundle rep y h) =
          ∑ h : Fin A, hzPushBundle rep y h * p h := by
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ = ∑ g : Fin A, y g * p (rep g) :=
        hzPushBundle_weighted rep y p
      _ = ∑ g : Fin A, p' g * y g := by
        apply Finset.sum_congr rfl
        intro g _
        rw [hprice g]
        ring
      _ ≤ 1 := hycost

/-- Lowering prices to utility-identical representatives preserves the
restricted approximate HZ relation, including exact zero expenditure. -/
theorem restrictedHZ_of_priceRepresentatives {A : ℕ} (ζ : ℝ)
    (u x : Fin A → Fin A → ℝ) (p p' : Fin A → ℝ)
    (rep : Fin A → Fin A)
    (hHZ : IsRestrictedApproxHZ ζ u x p)
    (hutil : ∀ i g, u i (rep g) = u i g)
    (hprice : ∀ g, p' g = p (rep g))
    (hle : ∀ g, p' g ≤ p g) :
    IsRestrictedApproxHZ ζ u x p' := by
  rcases hHZ with ⟨hx, hp, hzero, hbudget, hbest, hno⟩
  have hp' : ∀ g, 0 ≤ p' g := by
    intro g
    rw [hprice g]
    exact hp (rep g)
  refine ⟨hx, hp', ?_, ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hzero
    refine ⟨g, ?_⟩
    have hlow := hle g
    have hnonneg := hp' g
    linarith
  · intro i
    have hspend : matchingSpending p' x i ≤ matchingSpending p x i := by
      unfold matchingSpending
      apply Finset.sum_le_sum
      intro g _
      exact mul_le_mul_of_nonneg_left (hle g) (hx.1 i g)
    exact (hspend.trans (hbudget i))
  · intro i y hy
    have hpush : IsHZBudgetBundle p (hzPushBundle rep y) :=
      hzPushBundle_budget p p' rep y hprice hy
    have hval : (∑ g : Fin A, y g * u i g) =
        ∑ h : Fin A, hzPushBundle rep y h * u i h := by
      rw [hzPushBundle_weighted]
      apply Finset.sum_congr rfl
      intro g _
      rw [hutil i g]
    calc
      (∑ g : Fin A, y g * u i g) =
          ∑ h : Fin A, hzPushBundle rep y h * u i h := hval
      _ ≤ crossValue u x i i + ζ := hbest i (hzPushBundle rep y) hpush
  · apply (noZeroValueExpenditure_iff_pointwise u x p' hx.1 hp').2
    intro i g hg
    have hpoint :=
      (noZeroValueExpenditure_iff_pointwise u x p hx.1 hp).mp hno
    have hold := hpoint i g hg
    have hnonneg := mul_nonneg (hp' g) (hx.1 i g)
    have hupper := mul_le_mul_of_nonneg_right (hle g) (hx.1 i g)
    linarith

end FairDivision.FE.Hardness
