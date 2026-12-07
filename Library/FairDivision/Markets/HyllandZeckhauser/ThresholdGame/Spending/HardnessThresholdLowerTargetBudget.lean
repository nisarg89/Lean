import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdConcreteTargetAccount

/-!
# Lower-link target payment obeys the actual HZ row budgets

The low and middle target groups are disjoint. Their combined payment by a
lower-link buyer is a sub-sum of that buyer's total nonnegative spending,
so the restricted-HZ budget inequality bounds the whole lower population.
This is the upper side of the Claim-3 lower-link account error; the matching
lower side still needs the manuscript's demand multiplier/price-window proof.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

variable {n : ℕ} (s : ThresholdMarketScale) (G : ThresholdGraph n)

theorem lowGoodSetFin_disjoint_middleGoodSetFin
    (hG : G.IsAdmissible) (v : Fin n) :
    Disjoint
      (s.goodSetFin G hG (s.lowGoodSet G v))
      (s.goodSetFin G hG (s.middleGoodSet G v)) := by
  apply Finset.disjoint_left.mpr
  intro g hlow hmiddle
  have hlow' := (s.mem_goodSetFin_iff G hG
    (s.lowGoodSet G v) g).mp hlow
  have hmiddle' := (s.mem_goodSetFin_iff G hG
    (s.middleGoodSet G v) g).mp hmiddle
  exact (Finset.disjoint_left.mp
    (s.lowGoodSet_disjoint_middleGoodSet G v)) hlow' hmiddle'

/-- Actual lower-link payment on low and middle target goods is at most
the number of lower-link buyers times their HZ budget allowance. -/
theorem targetLowerPaymentFin_le_budgets
    (hG : G.IsAdmissible) (v : Fin n) (ε : ℝ)
    (x : Fin (s.marketSize G) → Fin (s.marketSize G) → ℝ)
    (p : Fin (s.marketSize G) → ℝ)
    (hHZ : IsRestrictedApproxHZ ε (s.marketValueFin G hG) x p) :
    s.targetLowerPaymentFin G hG v x p ≤
      ((s.targetRolePayersFin G (fun r => r = .lower v)).card : ℝ) *
        (1 + ε) := by
  classical
  let I := s.targetRolePayersFin G (fun r => r = .lower v)
  let L := s.goodSetFin G hG (s.lowGoodSet G v)
  let M := s.goodSetFin G hG (s.middleGoodSet G v)
  have hdisj : Disjoint L M :=
    s.lowGoodSetFin_disjoint_middleGoodSetFin G hG v
  have hrow (i : Fin (s.marketSize G)) :
      (∑ g ∈ L, p g * x i g) +
        (∑ g ∈ M, p g * x i g) ≤ 1 + ε := by
    have hsubset : (∑ g ∈ L ∪ M, p g * x i g) ≤
        ∑ g : Fin (s.marketSize G), p g * x i g := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by
          intro g _ _
          exact mul_nonneg (hHZ.2.1 g) (hHZ.1.1 i g))
    rw [Finset.sum_union hdisj] at hsubset
    have hbudget := hHZ.2.2.2.1 i
    unfold matchingSpending at hbudget
    have hcost : (∑ g : Fin (s.marketSize G), p g * x i g) ≤
        (∑ g : Fin (s.marketSize G), x i g * p g) := by
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro g _
      ring
    linarith
  have hsum : (∑ i ∈ I,
      ((∑ g ∈ L, p g * x i g) +
        (∑ g ∈ M, p g * x i g))) ≤
      ∑ _i ∈ I, (1 + ε) := by
    exact Finset.sum_le_sum (fun i _ => hrow i)
  simpa only [targetLowerPaymentFin, targetPaymentFin,
    Finset.sum_add_distrib, I, L, M,
    Finset.sum_const, nsmul_eq_mul, ← mul_add] using hsum

end ThresholdMarketScale
end FairDivision.FE.Hardness
