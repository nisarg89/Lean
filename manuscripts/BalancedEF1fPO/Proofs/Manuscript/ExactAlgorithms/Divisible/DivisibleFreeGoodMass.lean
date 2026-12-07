import FairDivision.Markets.FiniteAllocations.DivisibleBudgetDemand

/-!
# A free positive good saturates every demanded row

In the at-most-mass pseudo-market, if some item has zero price and positive
value to an agent, that agent's utility-maximizing row has exact mass `q`.
Otherwise one can add the missing mass of the free good without changing
expenditure and strictly increase utility.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Demand for positive goods saturates the mass constraint whenever an item
has zero price. -/
theorem divisible_demand_mass_eq_of_free_good {m : ℕ} {q budget : ℝ}
    (v p z : Fin m → ℝ) (g : Fin m)
    (hpg : p g = 0) (hvg : 0 < v g)
    (hz : z ∈ divisibleBudgetDemand m q budget v p) :
    (∑ h : Fin m, z h) = q := by
  have hmass_le := hz.1.1.2
  by_contra hne
  have hmass_lt : (∑ h : Fin m, z h) < q := lt_of_le_of_ne hmass_le hne
  let δ : ℝ := q - ∑ h : Fin m, z h
  have hδ : 0 < δ := sub_pos.mpr hmass_lt
  let z' : Fin m → ℝ := fun h => z h + if h = g then δ else 0
  have hnonneg (h : Fin m) : 0 ≤ z' h := by
    dsimp [z']
    exact add_nonneg (hz.1.1.1 h) (by split_ifs <;> positivity)
  have hsum : (∑ h : Fin m, z' h) = q := by
    simp only [z', Finset.sum_add_distrib]
    simp [δ]
  have hcost : divisibleBundleCost p z' = divisibleBundleCost p z := by
    simp only [divisibleBundleCost, z', mul_add, Finset.sum_add_distrib]
    simp [mul_ite, hpg]
  have hz' : z' ∈ divisibleBudgetRow m q budget p := by
    exact ⟨⟨hnonneg, hsum.le⟩, hcost.trans_le hz.1.2⟩
  have hopt := hz.2 hz'
  have hutility : divisibleBundleUtility v z' =
      divisibleBundleUtility v z + v g * δ := by
    simp only [divisibleBundleUtility, Fintype.linearCombination_apply,
      smul_eq_mul, z', add_mul, Finset.sum_add_distrib]
    simp [mul_comm]
  change divisibleBundleUtility v z' ≤ divisibleBundleUtility v z at hopt
  rw [hutility] at hopt
  nlinarith [mul_pos hvg hδ]

end FairDivision.FE
