import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleFreeGoodMass
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePriceCeiling
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleMarketResponse

/-!
# Exact market clearing from an at-most-mass fixed point

Price best response first rules out excess item demand. If one item remained
undersold, its price would be zero. Positivity of singleton values then forces
every row to use its full mass allowance, making total demand equal total
supply and contradicting the undersold item.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- If all rows use their full equal-mass allowance and no item is
oversubscribed, every item clears. -/
theorem divisible_supply_exact_of_full_rows {n m : ℕ}
    (hn : 0 < n) (x : Fin n → Fin m → ℝ)
    (hsupply : ∀ g, (∑ i : Fin n, x i g) ≤ 1)
    (hrows : ∀ i, (∑ g : Fin m, x i g) = (m : ℝ) / (n : ℝ)) :
    ∀ g, (∑ i : Fin n, x i g) = 1 := by
  intro g
  apply le_antisymm (hsupply g)
  by_contra hnot
  have hlt : (∑ i : Fin n, x i g) < 1 := lt_of_not_ge hnot
  have hsum_lt : (∑ h : Fin m, ∑ i : Fin n, x i h) <
      ∑ h : Fin m, (1 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro h _
      exact hsupply h
    · exact ⟨g, Finset.mem_univ _, hlt⟩
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hsum_eq : (∑ h : Fin m, ∑ i : Fin n, x i h) = (m : ℝ) := by
    calc
      (∑ h : Fin m, ∑ i : Fin n, x i h) =
          ∑ i : Fin n, ∑ h : Fin m, x i h := Finset.sum_comm
      _ = ∑ i : Fin n, (m : ℝ) / (n : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hrows i)
      _ = (n : ℝ) * ((m : ℝ) / (n : ℝ)) := by simp
      _ = (m : ℝ) := by field_simp [hnreal]
  have hsum_one : (∑ h : Fin m, (1 : ℝ)) = (m : ℝ) := by simp
  rw [hsum_eq, hsum_one] at hsum_lt
  exact (lt_irrefl _) hsum_lt

/-- A joint best-response fixed point with strictly positive goods clears all
unit item supplies. -/
theorem divisible_fixedPoint_clears {n m : ℕ}
    (hn : 0 < n) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i g, 0 < v i g)
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (cap : ℝ) (hcap : (n : ℝ) < cap)
    (hp : p ∈ FairDivision.Topology.finitePriceBox m cap)
    (hx : x ∈ divisibleCheapestAllocationResponse n m
      ((m : ℝ) / (n : ℝ)) 1 v p)
    (hbest : p ∈ divisiblePriceBestResponse m cap (divisibleExcess x)) :
    ∀ g, (∑ i : Fin n, x i g) = 1 := by
  have hprice (g : Fin m) : 0 ≤ p g := (hp g (Set.mem_univ g)).1
  have hrow (i : Fin n) :
      x i ∈ divisibleBudgetRow m ((m : ℝ) / (n : ℝ)) 1 p :=
    (divisibleCheapestDemand_subset_demand m _ 1 (v i) p (hx i)).1
  have hnonneg (i : Fin n) (g : Fin m) : 0 ≤ x i g :=
    (hrow i).1.1 g
  have hbudget (i : Fin n) : divisibleBundleCost p (x i) ≤ 1 :=
    (hrow i).2
  have hsupply (g : Fin m) : (∑ i : Fin n, x i g) ≤ 1 := by
    exact divisible_supply_le_one_at_best_response p x g cap hcap
      hprice hnonneg hbudget hbest
  by_cases hshort : ∃ g, (∑ i : Fin n, x i g) < 1
  · obtain ⟨g, hg⟩ := hshort
    have hzero : p g = 0 :=
      divisiblePriceBestResponse_neg
        ((Nat.cast_nonneg n).trans_lt hcap).le hbest g (by
          change (∑ i : Fin n, x i g) - 1 < 0
          linarith)
    have hrows (i : Fin n) :
        (∑ h : Fin m, x i h) = (m : ℝ) / (n : ℝ) := by
      exact divisible_demand_mass_eq_of_free_good (v i) p (x i) g
        hzero (hv i g)
        (divisibleCheapestDemand_subset_demand m _ 1 (v i) p (hx i))
    have hfull := divisible_supply_exact_of_full_rows hn x hsupply hrows g
    linarith
  · intro g
    exact le_antisymm (hsupply g) (le_of_not_gt (by
      intro hlt
      exact hshort ⟨g, hlt⟩))

end FairDivision.FE

namespace FairDivision.FE

/-- Complete unit supply and at-most equal row mass force every row to have
exactly equal mass. -/
theorem divisible_row_mass_exact_of_full_supply {n m : ℕ}
    (hn : 0 < n) (x : Fin n → Fin m → ℝ)
    (hrow_le : ∀ i, (∑ g : Fin m, x i g) ≤ (m : ℝ) / (n : ℝ))
    (hsupply : ∀ g, (∑ i : Fin n, x i g) = 1) :
    ∀ i, (∑ g : Fin m, x i g) = (m : ℝ) / (n : ℝ) := by
  intro i
  apply le_antisymm (hrow_le i)
  by_contra hnot
  have hlt : (∑ g : Fin m, x i g) < (m : ℝ) / (n : ℝ) :=
    lt_of_not_ge hnot
  have hsum_lt : (∑ j : Fin n, ∑ g : Fin m, x j g) <
      ∑ j : Fin n, (m : ℝ) / (n : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hrow_le j
    · exact ⟨i, Finset.mem_univ _, hlt⟩
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hleft : (∑ j : Fin n, ∑ g : Fin m, x j g) = (m : ℝ) := by
    calc
      (∑ j : Fin n, ∑ g : Fin m, x j g) =
          ∑ g : Fin m, ∑ j : Fin n, x j g := Finset.sum_comm
      _ = ∑ g : Fin m, (1 : ℝ) :=
        Finset.sum_congr rfl (fun g _ => hsupply g)
      _ = (m : ℝ) := by simp
  have hright : (∑ j : Fin n, (m : ℝ) / (n : ℝ)) = (m : ℝ) := by
    simp
    field_simp [hnreal]
  rw [hleft, hright] at hsum_lt
  exact (lt_irrefl _) hsum_lt

end FairDivision.FE
