import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRestrictedHZ

/-!
# Revenue bound for a uniformly priced reference group

Source Lemma 4.20 Claim 1 bounds reference prices above by dividing the
group's revenue by its supply. Restricted HZ makes all non-approver
expenditure on the group exactly zero. This finite accounting lemma gives
the resulting raw upper bound before substituting the source market's
anchor and other-approver counts.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- A group with common price `r` and unit supply receives no spending
from buyers who assign it zero utility. Its revenue is therefore at most
`(approver count) * (1+ε)`. The caller supplies a finite superset `J` of
all possible approvers; the named threshold market will instantiate it by
anchors together with the specified other buyers. -/
theorem hzUniformGroup_revenue_le_approverBudgets {A : ℕ}
    (ε r : ℝ) (u x : Fin A → Fin A → ℝ) (p : Fin A → ℝ)
    (hHZ : IsRestrictedApproxHZ ε u x p)
    (G J : Finset (Fin A))
    (hprice : ∀ g ∈ G, p g = r)
    (hzero : ∀ i ∉ J, ∀ g ∈ G, u i g = 0) :
    (G.card : ℝ) * r ≤ (J.card : ℝ) * (1 + ε) := by
  classical
  rcases hHZ with ⟨hx, hp, _, hspend, _, hrestricted⟩
  have hpoint :=
    (noZeroValueExpenditure_iff_pointwise u x p hx.1 hp).mp hrestricted
  have hrow (i : Fin A) :
      (∑ g ∈ G, p g * x i g) ≤ if i ∈ J then 1 + ε else 0 := by
    by_cases hi : i ∈ J
    · simp only [if_pos hi]
      calc
        (∑ g ∈ G, p g * x i g) = ∑ g ∈ G, x i g * p g := by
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
    · have hsum : (∑ g ∈ G, p g * x i g) = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        exact hpoint i g (hzero i hi g hg)
      simp only [if_neg hi]
      exact le_of_eq hsum
  calc
    (G.card : ℝ) * r = ∑ g ∈ G, p g := by
      calc
        (G.card : ℝ) * r = ∑ _g ∈ G, r := by simp
        _ = ∑ g ∈ G, p g := by
          apply Finset.sum_congr rfl
          intro g hg
          exact (hprice g hg).symm
    _ = ∑ i : Fin A, ∑ g ∈ G, p g * x i g := by
      calc
        (∑ g ∈ G, p g) =
            ∑ g ∈ G, ∑ i : Fin A, p g * x i g := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← Finset.mul_sum, hx.2.2 g, mul_one]
        _ = ∑ i : Fin A, ∑ g ∈ G, p g * x i g := by
          rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin A, if i ∈ J then 1 + ε else 0 := by
      apply Finset.sum_le_sum
      intro i _
      exact hrow i
    _ = (J.card : ℝ) * (1 + ε) := by simp [Finset.sum_ite]; ring

end FairDivision.FE.Hardness
