import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Exact revenue decomposition by approved buyer roles

This finite lemma is the clearing step behind Lemma 4.20 Claim 3.  It
keeps the approved-role coverage explicit: for each positive-price target
group, every buyer outside the three listed populations has zero value and
therefore zero expenditure by the restricted-HZ promise.  The market's
tagged role-utility lemmas must discharge that coverage separately for low,
middle, and high target goods.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A target good group's exact revenue equals the payment of three
disjoint approved populations.  An empty third population handles groups
with only two approved roles. -/
theorem hzTargetGroup_revenue_eq_rolePayments {A : ℕ}
    (ε : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (goods buyers₀ buyers₁ buyers₂ : Finset (Fin A))
    (hdisj01 : Disjoint buyers₀ buyers₁)
    (hdisj2 : Disjoint (buyers₀ ∪ buyers₁) buyers₂)
    (hcoverage : ∀ i, i ∉ buyers₀ → i ∉ buyers₁ → i ∉ buyers₂ →
      ∀ g ∈ goods, u i g = 0) :
    (∑ g ∈ goods, p g) =
      (∑ i ∈ buyers₀, ∑ g ∈ goods, p g * x i g) +
      (∑ i ∈ buyers₁, ∑ g ∈ goods, p g * x i g) +
      (∑ i ∈ buyers₂, ∑ g ∈ goods, p g * x i g) := by
  classical
  rcases hHZ with ⟨hx, hp, _, _, _, hrestricted⟩
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise u x p hx.1 hp).mp hrestricted
  let E : Fin A → ℝ := fun i => ∑ g ∈ goods, p g * x i g
  have houtside (i : Fin A)
      (hi : i ∉ buyers₀ ∪ buyers₁ ∪ buyers₂) : E i = 0 := by
    have hi₀ : i ∉ buyers₀ := by simp only [Finset.mem_union] at hi; tauto
    have hi₁ : i ∉ buyers₁ := by simp only [Finset.mem_union] at hi; tauto
    have hi₂ : i ∉ buyers₂ := by simp only [Finset.mem_union] at hi; tauto
    dsimp [E]
    apply Finset.sum_eq_zero
    intro g hg
    exact hpoint i g (hcoverage i hi₀ hi₁ hi₂ g hg)
  calc
    (∑ g ∈ goods, p g) = ∑ i : Fin A, E i := by
      dsimp [E]
      calc
        (∑ g ∈ goods, p g) =
            ∑ g ∈ goods, ∑ i : Fin A, p g * x i g := by
              apply Finset.sum_congr rfl
              intro g _
              rw [← Finset.mul_sum, hx.2.2 g, mul_one]
        _ = ∑ i : Fin A, ∑ g ∈ goods, p g * x i g := by
          rw [Finset.sum_comm]
    _ = ∑ i ∈ buyers₀ ∪ buyers₁ ∪ buyers₂, E i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact houtside i hi
    _ = (∑ i ∈ buyers₀, E i) +
          (∑ i ∈ buyers₁, E i) +
          (∑ i ∈ buyers₂, E i) := by
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj01]
    _ = (∑ i ∈ buyers₀, ∑ g ∈ goods, p g * x i g) +
          (∑ i ∈ buyers₁, ∑ g ∈ goods, p g * x i g) +
          (∑ i ∈ buyers₂, ∑ g ∈ goods, p g * x i g) := rfl

end FairDivision.FE.Hardness
