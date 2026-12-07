import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZReferenceRevenue

/-!
# Revenue accounting with one separately bounded buyer population

The low-good revenue step in Claim 1 must charge floor buyers by their
**actual low expenditure**, not by their full budgets. This generic finite
identity separates one selected population from two budget-charged
populations. The threshold-market instantiation still needs a proof that
these three sets exhaust all positive-value low buyers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Uniformly priced group revenue is bounded by the first population's
actual expenditure plus the full approximate budgets of two other
populations. Overlaps only weaken the bound, so disjointness is unnecessary. -/
theorem hzUniformGroup_revenue_le_selectedPlusTwoBudgets {A : ℕ}
    (ε q : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (G I₀ I₁ I₂ : Finset (Fin A))
    (hprice : ∀ g ∈ G, p g = q)
    (hzero : ∀ i, i ∉ I₀ → i ∉ I₁ → i ∉ I₂ →
      ∀ g ∈ G, u i g = 0) :
    (G.card : ℝ) * q ≤
      (∑ i ∈ I₀, ∑ g ∈ G, p g * x i g) +
        ((I₁.card : ℝ) + (I₂.card : ℝ)) * (1 + ε) := by
  classical
  rcases hHZ with ⟨hx, hp, _, hspend, _, hrestricted⟩
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise u x p hx.1 hp).mp hrestricted
  let E : Fin A → ℝ := fun i => ∑ g ∈ G, p g * x i g
  have hE0 (i : Fin A) : 0 ≤ E i := by
    dsimp [E]
    apply Finset.sum_nonneg
    intro g _
    exact mul_nonneg (hp g) (hx.1 i g)
  have hEbudget (i : Fin A) : E i ≤ 1 + ε := by
    calc
      E i = ∑ g ∈ G, x i g * p g := by
        dsimp [E]
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ ≤ ∑ g : Fin A, x i g * p g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ G
        · intro g _ _
          exact mul_nonneg (hx.1 i g) (hp g)
      _ = matchingSpending p x i := rfl
      _ ≤ 1 + ε := hspend i
  have hrow (i : Fin A) : E i ≤
      (if i ∈ I₀ then E i else 0) +
        (if i ∈ I₁ then 1 + ε else 0) +
        (if i ∈ I₂ then 1 + ε else 0) := by
    by_cases hi₀ : i ∈ I₀
    · simp only [if_pos hi₀]
      by_cases hi₁ : i ∈ I₁ <;>
        by_cases hi₂ : i ∈ I₂ <;>
        simp [hi₁, hi₂] <;> linarith [hEbudget i, hE0 i]
    · by_cases hi₁ : i ∈ I₁
      · simp only [if_neg hi₀, if_pos hi₁]
        by_cases hi₂ : i ∈ I₂ <;>
          simp [hi₂] <;> linarith [hEbudget i, hE0 i]
      · by_cases hi₂ : i ∈ I₂
        · simpa [hi₀, hi₁, hi₂] using hEbudget i
        · have hz : E i = 0 := by
            dsimp [E]
            apply Finset.sum_eq_zero
            intro g hg
            exact hpoint i g (hzero i hi₀ hi₁ hi₂ g hg)
          simp [hi₀, hi₁, hi₂, hz]
  have hsum : (∑ i : Fin A, E i) ≤
      (∑ i ∈ I₀, E i) +
        ((I₁.card : ℝ) + (I₂.card : ℝ)) * (1 + ε) := by
    calc
      (∑ i : Fin A, E i) ≤
          ∑ i : Fin A,
            ((if i ∈ I₀ then E i else 0) +
              (if i ∈ I₁ then 1 + ε else 0) +
              (if i ∈ I₂ then 1 + ε else 0)) := by
                apply Finset.sum_le_sum
                intro i _
                exact hrow i
      _ = (∑ i ∈ I₀, E i) +
            ((I₁.card : ℝ) + (I₂.card : ℝ)) * (1 + ε) := by
              simp [Finset.sum_add_distrib, Finset.sum_ite]
              ring
  calc
    (G.card : ℝ) * q = ∑ g ∈ G, p g := by
      calc
        (G.card : ℝ) * q = ∑ _g ∈ G, q := by simp
        _ = ∑ g ∈ G, p g := by
          apply Finset.sum_congr rfl
          intro g hg
          exact (hprice g hg).symm
    _ = ∑ i : Fin A, E i := by
      dsimp [E]
      calc
        (∑ g ∈ G, p g) =
            ∑ g ∈ G, ∑ i : Fin A, p g * x i g := by
              apply Finset.sum_congr rfl
              intro g _
              rw [← Finset.mul_sum, hx.2.2 g, mul_one]
        _ = ∑ i : Fin A, ∑ g ∈ G, p g * x i g := by
          rw [Finset.sum_comm]
    _ ≤ (∑ i ∈ I₀, ∑ g ∈ G, p g * x i g) +
        ((I₁.card : ℝ) + (I₂.card : ℝ)) * (1 + ε) := hsum

end FairDivision.FE.Hardness
