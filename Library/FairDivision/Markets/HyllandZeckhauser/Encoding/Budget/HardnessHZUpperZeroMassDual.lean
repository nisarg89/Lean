import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZDemandSlack

/-!
# Zero mass-dual multiplier from expensive approved goods

Claim 1 uses the global utility-one price floor and the target/reference
floors to make every good valued by an upper buyer cost more than one. Any
optimal unit-mass demand bundle then contains positive zero-value mass.
The exact finite LP dual equality forces its mass multiplier `mu` to zero.
This is
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A unit-budget, unit-mass bundle must contain positive mass on a
zero-value good if every nonzero-value good costs at least `1+d`. -/
theorem hzBudgetBundle_has_zeroValueMass {A : ℕ}
    (d : ℝ) (hd : 0 < d)
    (u p y : Fin A → ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hpriced : ∀ g, u g ≠ 0 → 1 + d ≤ p g)
    (hy : IsHZBudgetBundle p y) :
    ∃ g : Fin A, 0 < y g ∧ u g = 0 := by
  classical
  by_contra hnone
  have hrow (g : Fin A) : (1 + d) * y g ≤ p g * y g := by
    by_cases hu : u g = 0
    · have hy0 : y g = 0 := by
        have hnot : ¬ 0 < y g := by
          intro hpos
          exact hnone ⟨g, hpos, hu⟩
        exact le_antisymm (le_of_not_gt hnot) (hy.1 g)
      simp [hy0]
    · exact mul_le_mul_of_nonneg_right (hpriced g hu) (hy.1 g)
  have hsum : (1 + d) * (∑ g : Fin A, y g) ≤
      ∑ g : Fin A, p g * y g := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun g _ => hrow g)
  rw [hy.2.1] at hsum
  linarith [hy.2.2]

/-- Complementary slackness derived directly from the dual equality:
positive zero-value mass forces the nonnegative mass multiplier to vanish. -/
theorem hzOptimalDual_mu_zero_of_zeroValueMass {A : ℕ}
    (u p : Fin A → ℝ) (β μ : ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hdual : IsHZDemandDualOptimal u p β μ)
    (hzero : ∀ y : Fin A → ℝ, IsHZBudgetBundle p y →
      ∃ g : Fin A, 0 < y g ∧ u g = 0) :
    μ = 0 := by
  classical
  rcases hdual with ⟨hβ0, _, hμ0, hfeasible, y, hy, hvalue⟩
  obtain ⟨g₀, hy₀, hu₀⟩ := hzero y hy
  let t : Fin A → ℝ := fun g => y g * (β * p g + μ - u g)
  have ht (g : Fin A) : 0 ≤ t g :=
    mul_nonneg (hy.1 g) (sub_nonneg.mpr (hfeasible g))
  have hsumEq : (∑ g : Fin A, t g) =
      β * (∑ g : Fin A, p g * y g) +
        μ * (∑ g : Fin A, y g) -
          (∑ g : Fin A, y g * u g) := by
    calc
      (∑g : Fin A,t g)=∑g : Fin A,(β*(p g*y g)+μ*y g-y g*u g) := by
        apply Finset.sum_congr rfl
        intro g _
        dsimp [t]
        ring
      _=β*(∑g : Fin A,p g*y g)+μ*(∑g : Fin A,y g)-
          (∑g : Fin A,y g*u g) := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
          ←Finset.mul_sum,←Finset.mul_sum]
  have hsumNonneg : 0 ≤ ∑ g : Fin A, t g :=
    Finset.sum_nonneg (fun g _ => ht g)
  have hβspend : β * (∑ g : Fin A, p g * y g) ≤ β := by
    nlinarith [mul_le_mul_of_nonneg_left hy.2.2 hβ0]
  have hsumNonpos : (∑ g : Fin A, t g) ≤ 0 := by
    rw [hsumEq, hy.2.1, hvalue]
    linarith
  have hsumZero : (∑ g : Fin A, t g) = 0 :=
    le_antisymm hsumNonpos hsumNonneg
  have ht₀ : t g₀ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun g _ => ht g)).mp hsumZero g₀ (Finset.mem_univ _)
  have hβp : 0 ≤ β * p g₀ := mul_nonneg hβ0 (hp g₀)
  have hcore : β * p g₀ + μ = 0 := by
    have hmul : y g₀ * (β * p g₀ + μ) = 0 := by
      simpa only [t, hu₀, sub_zero] using ht₀
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hy₀)
  linarith

/-- Every optimal dual for the expensive-approved-goods row has zero
mass multiplier. The theorem does not rely on selecting a special dual. -/
theorem hzOptimalDual_mu_zero_of_approvedPriceFloor {A : ℕ}
    (d : ℝ) (hd : 0 < d)
    (u p : Fin A → ℝ) (β μ : ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hpriced : ∀ g, u g ≠ 0 → 1 + d ≤ p g)
    (hdual : IsHZDemandDualOptimal u p β μ) :
    μ = 0 := by
  exact hzOptimalDual_mu_zero_of_zeroValueMass u p β μ hp hdual
    (fun y hy => hzBudgetBundle_has_zeroValueMass d hd u p y hp hpriced hy)


/-- The same zero-value filler conclusion needs only strict prices above
one. The finite strict-sum step avoids choosing a common numerical gap. -/
theorem hzBudgetBundle_has_zeroValueMass_of_strictFloor {A : ℕ}
    (u p y : Fin A → ℝ)
    (hpriced : ∀ g, u g ≠ 0 → 1 < p g)
    (hy : IsHZBudgetBundle p y) :
    ∃ g : Fin A, 0 < y g ∧ u g = 0 := by
  classical
  by_contra hnone
  have hzero (g : Fin A) (hu : u g = 0) : y g = 0 := by
    have hnot : ¬ 0 < y g := by
      intro hpos
      exact hnone ⟨g, hpos, hu⟩
    exact le_antisymm (le_of_not_gt hnot) (hy.1 g)
  have hsome : ∃ g : Fin A, 0 < y g := by
    by_contra hnonepos
    have hall : ∀ g : Fin A, y g = 0 := by
      intro g
      have hnot : ¬ 0 < y g := by
        intro hpos
        exact hnonepos ⟨g, hpos⟩
      exact le_antisymm (le_of_not_gt hnot) (hy.1 g)
    have hsum : (∑ g : Fin A, y g) = 0 := by simp [hall]
    linarith [hy.2.1]
  obtain ⟨g₀, hy₀⟩ := hsome
  have hu₀ : u g₀ ≠ 0 := by
    intro hu
    linarith [hzero g₀ hu]
  have hle (g : Fin A) : y g ≤ p g * y g := by
    by_cases hu : u g = 0
    · simp [hzero g hu]
    · have hp := le_of_lt (hpriced g hu)
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (hy.1 g)]
  have hlt : y g₀ < p g₀ * y g₀ := by
    nlinarith [mul_pos (sub_pos.mpr (hpriced g₀ hu₀)) hy₀]
  have hsumlt : (∑ g : Fin A, y g) <
      ∑ g : Fin A, p g * y g :=
    Finset.sum_lt_sum (fun g _ => hle g)
      ⟨g₀, Finset.mem_univ _, hlt⟩
  linarith [hy.2.1, hy.2.2]

/-- A strict pointwise approved-price floor suffices to zero every
optimal demand dual's mass multiplier, without a uniform margin. -/
theorem hzOptimalDual_mu_zero_of_strictApprovedFloor {A : ℕ}
    (u p : Fin A → ℝ) (β μ : ℝ)
    (hp : ∀ g, 0 ≤ p g)
    (hpriced : ∀ g, u g ≠ 0 → 1 < p g)
    (hdual : IsHZDemandDualOptimal u p β μ) :
    μ = 0 := by
  exact hzOptimalDual_mu_zero_of_zeroValueMass u p β μ hp hdual
    (fun y hy => hzBudgetBundle_has_zeroValueMass_of_strictFloor
      u p y hpriced hy)

end FairDivision.FE.Hardness
