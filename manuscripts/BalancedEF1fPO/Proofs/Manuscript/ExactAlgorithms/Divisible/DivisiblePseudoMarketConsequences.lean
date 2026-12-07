import FairDivision.Markets.Matching.DivisibleSupportedFace

/-!
# Finite pseudo-market consequences for equal-mass divisible allocations

The positive-goods existence theorem invoked by the FE manuscript produces an
allocation at common item prices and equal budgets. The cheapest-bundle
selection makes that allocation Pareto optimal. This module isolates the
finite arithmetic consequences: any such certificate is envy-free and Pareto
optimal in the equal-mass transportation polytope. Constructing the
pseudo-market certificate remains a separate existence obligation.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Expenditure of an agent's fractional row at common item prices. -/
def divisibleRowCost {n m : ℕ} (p : Fin m → ℝ)
    (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ g : Fin m, p g * x i g

/-- Every equal-mass feasible row is a nonnegative bundle of mass `m/n`. -/
theorem divisible_row_feasible {n m : ℕ}
    (x : Fin n → Fin m → ℝ) (hx : IsEqualMassFractional x)
    (i : Fin n) :
    (∀ g, 0 ≤ x i g) ∧
      (∑ g : Fin m, x i g) = (m : ℝ) / (n : ℝ) :=
  ⟨hx.1 i, hx.2.2 i⟩

/-- The cost of a complete fractional allocation is independent of its
row split: it equals the total item price. -/
theorem divisible_total_cost {n m : ℕ}
    (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x) :
    (∑ i : Fin n, divisibleRowCost p x i) = ∑ g : Fin m, p g := by
  unfold divisibleRowCost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.mul_sum, hx.2.1 g, mul_one]

/-- Equal-budget demand at common prices implies envy-freeness. -/
theorem divisibleEF_of_pseudoMarket {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (p : Fin m → ℝ) (budget : ℝ)
    (hbudget : ∀ i, divisibleRowCost p x i ≤ budget)
    (hdemand : ∀ (i : Fin n) (z : Fin m → ℝ),
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ) →
      (∑ g : Fin m, p g * z g) ≤ budget →
      (∑ g : Fin m, z g * v i g) ≤ fractionalValue v x i) :
    IsDivisibleEF v x := by
  intro i j
  exact hdemand i (x j) (hx.1 j) (hx.2.2 j) (hbudget j)

/-- Demand optimality plus the cheapest-bundle selection excludes a Pareto
improvement. The latter needs to compare prices only when utility is equal;
strict improvements cost more than the common budget by demand optimality. -/
theorem divisiblePO_of_pseudoMarket {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (p : Fin m → ℝ) (budget : ℝ)
    (hbudget : ∀ i, divisibleRowCost p x i ≤ budget)
    (hdemand : ∀ (i : Fin n) (z : Fin m → ℝ),
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ) →
      (∑ g : Fin m, p g * z g) ≤ budget →
      (∑ g : Fin m, z g * v i g) ≤ fractionalValue v x i)
    (hcheapest : ∀ (i : Fin n) (z : Fin m → ℝ),
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ) →
      (∑ g : Fin m, z g * v i g) = fractionalValue v x i →
      divisibleRowCost p x i ≤ ∑ g : Fin m, p g * z g) :
    IsDivisiblePO v x := by
  intro y hy ⟨hweak, k, hstrict⟩
  have hcost_le (i : Fin n) :
      divisibleRowCost p x i ≤ divisibleRowCost p y i := by
    rcases lt_or_eq_of_le (hweak i) with hlt | heq
    · have htoo_expensive : budget < divisibleRowCost p y i := by
        by_contra hnot
        have hybudget : divisibleRowCost p y i ≤ budget := le_of_not_gt hnot
        have hopt := hdemand i (y i) (hy.1 i) (hy.2.2 i) hybudget
        exact (not_lt_of_ge hopt) hlt
      exact (hbudget i).trans htoo_expensive.le
    · exact hcheapest i (y i) (hy.1 i) (hy.2.2 i) heq.symm
  have hcost_lt : divisibleRowCost p x k < divisibleRowCost p y k := by
    have htoo_expensive : budget < divisibleRowCost p y k := by
      by_contra hnot
      have hybudget : divisibleRowCost p y k ≤ budget := le_of_not_gt hnot
      have hopt := hdemand k (y k) (hy.1 k) (hy.2.2 k) hybudget
      exact (not_lt_of_ge hopt) hstrict
    exact (hbudget k).trans_lt htoo_expensive
  have hsum_lt :
      (∑ i : Fin n, divisibleRowCost p x i) <
        ∑ i : Fin n, divisibleRowCost p y i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact hcost_le i
    · exact ⟨k, Finset.mem_univ _, hcost_lt⟩
  rw [divisible_total_cost p x hx, divisible_total_cost p y hy] at hsum_lt
  exact (lt_irrefl _) hsum_lt

/-- A common-price pseudo-market certificate has both properties needed by
the manuscript's signed-value reduction. -/
theorem divisibleEFPO_of_pseudoMarket {n m : ℕ}
    (v x : Fin n → Fin m → ℝ)
    (hx : IsEqualMassFractional x)
    (p : Fin m → ℝ) (budget : ℝ)
    (hbudget : ∀ i, divisibleRowCost p x i ≤ budget)
    (hdemand : ∀ (i : Fin n) (z : Fin m → ℝ),
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ) →
      (∑ g : Fin m, p g * z g) ≤ budget →
      (∑ g : Fin m, z g * v i g) ≤ fractionalValue v x i)
    (hcheapest : ∀ (i : Fin n) (z : Fin m → ℝ),
      (∀ g, 0 ≤ z g) →
      (∑ g : Fin m, z g) = (m : ℝ) / (n : ℝ) →
      (∑ g : Fin m, z g * v i g) = fractionalValue v x i →
      divisibleRowCost p x i ≤ ∑ g : Fin m, p g * z g) :
    IsDivisibleEF v x ∧ IsDivisiblePO v x :=
  ⟨divisibleEF_of_pseudoMarket v x hx p budget hbudget hdemand,
    divisiblePO_of_pseudoMarket v x hx p budget hbudget hdemand hcheapest⟩

end FairDivision.FE
