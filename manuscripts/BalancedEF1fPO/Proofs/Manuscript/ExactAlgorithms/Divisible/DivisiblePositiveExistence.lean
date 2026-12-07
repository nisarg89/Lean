import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMarketFixedPoint
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMassClearing
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleCheapestConsequences

/-!
# Positive-goods divisible EF and Pareto existence

This is the FE manuscript's positive-goods dependency. The joint
price-allocation Kakutani fixed point is converted to complete equal-mass
allocation and then to envy-freeness and Pareto optimality.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every strictly positive additive-goods instance with at least one agent
has an equal-mass fractional allocation that is envy-free and Pareto optimal. -/
theorem exists_positive_divisibleEFPO {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 < v i g) :
    ∃ x : Fin n → Fin m → ℝ,
      IsEqualMassFractional x ∧ IsDivisibleEF v x ∧ IsDivisiblePO v x := by
  have hq : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
  have hcap0 : 0 ≤ (n : ℝ) + 1 := by positivity
  have hcap : (n : ℝ) < (n : ℝ) + 1 := by norm_num
  obtain ⟨p, x, hp, _, hbest, hcheap⟩ :=
    exists_divisibleMarketFixedPoint n m
      ((m : ℝ) / (n : ℝ)) 1 ((n : ℝ) + 1)
      hq (by norm_num) hcap0 v
  have hsupply : ∀ g, (∑ i : Fin n, x i g) = 1 :=
    divisible_fixedPoint_clears hn v hv p x ((n : ℝ) + 1)
      hcap hp hcheap hbest
  have hrows : ∀ i, (∑ g : Fin m, x i g) =
      (m : ℝ) / (n : ℝ) := by
    apply divisible_row_mass_exact_of_full_supply hn x
    · intro i
      exact ((divisibleCheapestDemand_subset_demand m _ 1 (v i) p
        (hcheap i)).1).1.2
    · exact hsupply
  have hx : IsEqualMassFractional x := by
    refine ⟨?_, hsupply, hrows⟩
    intro i g
    exact ((divisibleCheapestDemand_subset_demand m _ 1 (v i) p
      (hcheap i)).1).1.1 g
  obtain ⟨hef, hpo⟩ := divisibleEFPO_of_cheapestDemand v x hx p hcheap
  exact ⟨x, hx, hef, hpo⟩

end FairDivision.FE
