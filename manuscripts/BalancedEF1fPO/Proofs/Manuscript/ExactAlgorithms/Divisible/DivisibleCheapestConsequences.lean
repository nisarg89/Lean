import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleCheapestDemand
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePseudoMarketConsequences

/-!
# EF and Pareto consequences of a cheapest-demand allocation

Once the joint fixed point has exact row mass and clears all items, its
cheapest-demand property supplies the two optimality premises already used by
the FE pseudo-market consequence theorem.
-/

set_option autoImplicit false

namespace FairDivision.FE

private theorem divisibleBundleUtility_eq_sum {m : ℕ}
    (v z : Fin m → ℝ) :
    divisibleBundleUtility v z = ∑ g : Fin m, z g * v g := by
  simp [divisibleBundleUtility, Fintype.linearCombination_apply, smul_eq_mul]

/-- Exact-mass complete allocation chosen from each cheapest-demand set is
both envy-free and Pareto optimal in the equal-mass polytope. -/
theorem divisibleEFPO_of_cheapestDemand {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (p : Fin m → ℝ)
    (hcheap : ∀ i, x i ∈ divisibleCheapestDemand m
      ((m : ℝ) / (n : ℝ)) 1 (v i) p) :
    IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  have hbudget (i : Fin n) : divisibleRowCost p x i ≤ 1 :=
    ((hcheap i).1).1.2
  have hdemand (i : Fin n) (z : Fin m → ℝ)
      (hz0 : ∀ g, 0 ≤ z g)
      (hzsum : (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ))
      (hzprice : (∑ g : Fin m, p g * z g) ≤ 1) :
      (∑ g : Fin m, z g * v i g) ≤ fractionalValue v x i := by
    have hzrow : z ∈ divisibleBudgetRow m ((m : ℝ) / (n : ℝ)) 1 p :=
      ⟨⟨hz0, hzsum.le⟩, hzprice⟩
    have hopt := ((hcheap i).1).2 hzrow
    change divisibleBundleUtility (v i) z ≤
      divisibleBundleUtility (v i) (x i) at hopt
    rw [divisibleBundleUtility_eq_sum,
      divisibleBundleUtility_eq_fractionalValue v x i] at hopt
    exact hopt
  have hcheapest (i : Fin n) (z : Fin m → ℝ)
      (hz0 : ∀ g, 0 ≤ z g)
      (hzsum : (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ))
      (hzutility : (∑ g : Fin m, z g * v i g) = fractionalValue v x i) :
      divisibleRowCost p x i ≤ ∑ g : Fin m, p g * z g := by
    by_cases hzprice : divisibleBundleCost p z ≤ 1
    · have hzrow : z ∈ divisibleBudgetRow m ((m : ℝ) / (n : ℝ)) 1 p :=
        ⟨⟨hz0, hzsum.le⟩, hzprice⟩
      have hzutility' : divisibleBundleUtility (v i) z =
          divisibleBundleUtility (v i) (x i) := by
        rw [divisibleBundleUtility_eq_sum,
          divisibleBundleUtility_eq_fractionalValue v x i]
        exact hzutility
      have hzdemand : z ∈ divisibleBudgetDemand m
          ((m : ℝ) / (n : ℝ)) 1 (v i) p := by
        constructor
        · exact hzrow
        · intro w hw
          change divisibleBundleUtility (v i) w ≤
            divisibleBundleUtility (v i) z
          rw [hzutility']
          exact ((hcheap i).1).2 hw
      have hmin := (hcheap i).2 hzdemand
      change -(divisibleBundleUtility p z) ≤
        -(divisibleBundleUtility p (x i)) at hmin
      have hcost : divisibleBundleCost p (x i) ≤ divisibleBundleCost p z := by
        simpa only [divisibleBundleUtility_eq_cost, neg_le_neg_iff] using hmin
      exact hcost
    · have hexp : 1 < divisibleBundleCost p z := lt_of_not_ge hzprice
      exact (hbudget i).trans hexp.le
  exact divisibleEFPO_of_pseudoMarket v x hx p 1 hbudget
    hdemand hcheapest

end FairDivision.FE
