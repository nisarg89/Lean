import FairDivision.Finite.ExactFairness.SupportedTransportationBasic

/-!
# Closed-set mass bound for column-stochastic matrices

If no positive matrix entry leaves a row set `S` for a column outside
`S`, the total mass of rows in `S` is at most `|S|`. This is the
counting fact behind the manuscript's surplus-to-deficit path lemma.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A set of rows closed under positive matrix entries cannot carry
more than one unit per member when every column has unit mass. -/
theorem closedSet_rowMass_le_card {n : ℕ}
    (K : Fin n → Fin n → ℝ) (hK : IsColumnStochastic K)
    (S : Finset (Fin n))
    (hclosed : ∀ i ∈ S, ∀ j ∉ S, K i j = 0) :
    (∑ i ∈ S, rowMass K i) ≤ (S.card : ℝ) := by
  classical
  have hrestrict (i : Fin n) (hi : i ∈ S) :
      (∑ j : Fin n, K i j) = ∑ j ∈ S, K i j := by
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun j _ hj => hclosed i hi j hj)).symm
  calc
    (∑ i ∈ S, rowMass K i) =
        ∑ i ∈ S, ∑ j ∈ S, K i j := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrestrict i hi
    _ = ∑ j ∈ S, ∑ i ∈ S, K i j := by rw [Finset.sum_comm]
    _ ≤ ∑ j ∈ S, ∑ i : Fin n, K i j := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.subset_univ S
          · intro i _ _
            exact hK.1 i j
    _ = (S.card : ℝ) := by simp [hK.2]

end FairDivision.Finite
