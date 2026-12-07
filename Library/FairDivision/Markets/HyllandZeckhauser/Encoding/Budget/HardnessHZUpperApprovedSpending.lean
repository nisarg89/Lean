import FairDivision.Markets.HyllandZeckhauser.Encoding.Budget.HardnessHZUpperZeroMassDual

/-!
# Approved spending of an expensive-option HZ buyer

After the preceding zero-mass-multiplier lemma, the optimal demand value is
`beta`. Approximate best response and dual feasibility force the actual row
to spend nearly its full budget. Restricted HZ makes all zero-value spending
vanish, so this is exactly approved spending.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Approximate best response and a zero mass multiplier force an HZ buyer
to spend at least nine tenths of its unit budget. -/
theorem hzBuyer_spending_ge_nineTenths_of_zeroMassDual {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 50)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (β μ : ℝ)
    (hdual : IsHZDemandDualOptimal (u i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β) :
    (9 / 10 : ℝ) ≤ matchingSpending p x i := by
  classical
  rcases hHZ with ⟨hx, _, _, _, hbest, _⟩
  rcases hdual with ⟨_, _, _, hfeasible, y, hy, hvalue⟩
  have hnear := hbest i y hy
  rw [hvalue, hμ] at hnear
  have hutility : crossValue u x i i ≤ β * matchingSpending p x i := by
    unfold crossValue matchingSpending
    calc
      (∑ g : Fin A, x i g * u i g) ≤
          ∑ g : Fin A, x i g * (β * p g) := by
            apply Finset.sum_le_sum
            intro g _
            have hg : u i g ≤ β * p g := by
              simpa [hμ] using hfeasible g
            exact mul_le_mul_of_nonneg_left hg (hx.1 i g)
      _ = β * (∑ g : Fin A, x i g * p g) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        ring
  by_contra hnot
  have hlt : matchingSpending p x i < 9 / 10 := lt_of_not_ge hnot
  have hdef : 0 ≤ 1 - matchingSpending p x i := by linarith
  have hmul := mul_le_mul_of_nonneg_right hβ hdef
  have hstrict : (1 / 50 : ℝ) <
      (1 / 5) * (1 - matchingSpending p x i) := by
    nlinarith
  nlinarith [hnear, hutility, hmul, hstrict]

/-- Restricted HZ identifies approved expenditure with total expenditure
whenever all goods outside `S` have zero value for the buyer. -/
theorem hzApprovedExpenditure_eq_spending {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (i : Fin A) (S : Finset (Fin A))
    (hzero : ∀ g ∉ S, u i g = 0) :
    (∑ g ∈ S, p g * x i g) = matchingSpending p x i := by
  classical
  have hpoint := (noZeroValueExpenditure_iff_pointwise
    u x p hHZ.1.1 hHZ.2.1).mp hHZ.2.2.2.2.2
  have hsum : (∑ g ∈ S, p g * x i g) =
      ∑ g : Fin A, p g * x i g := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro g _ hg
    exact hpoint i g (hzero g hg)
  calc
    (∑ g ∈ S, p g * x i g) =
        ∑ g : Fin A, p g * x i g := hsum
    _ = matchingSpending p x i := by
      unfold matchingSpending
      apply Finset.sum_congr rfl
      intro g _
      ring

/-- A finite population of identical common-dual buyers spends at least
nine tenths of its aggregate budget on its approved groups. -/
theorem hzPopulation_approvedExpenditure_ge_nineTenths {A : ℕ}
    (ε : ℝ) (hε : 0 ≤ ε) (hεhi : ε ≤ 1 / 50)
    (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (I S : Finset (Fin A)) (β μ : ℝ)
    (hdual : ∀ i ∈ I, IsHZDemandDualOptimal (u i) p β μ)
    (hμ : μ = 0) (hβ : 1 / 5 ≤ β)
    (hzero : ∀ i ∈ I, ∀ g ∉ S, u i g = 0) :
    (I.card : ℝ) * (9 / 10) ≤
      ∑ i ∈ I, ∑ g ∈ S, p g * x i g := by
  classical
  calc
    (I.card : ℝ) * (9 / 10) = ∑ _i ∈ I, (9 / 10 : ℝ) := by simp
    _ ≤ ∑ i ∈ I, matchingSpending p x i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hzBuyer_spending_ge_nineTenths_of_zeroMassDual
        ε hε hεhi u x p hHZ i β μ (hdual i hi) hμ hβ
    _ = ∑ i ∈ I, ∑ g ∈ S, p g * x i g := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hzApprovedExpenditure_eq_spending
        ε u x p hHZ i S (hzero i hi)).symm

end FairDivision.FE.Hardness
