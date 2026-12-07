import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessCopyProjectionCore

/-! # The original Hall population-capacity argument, generic in population size -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

/-- Restricting a row to a subset of copied source-good types cannot
increase its unit mass. This is the existing copied-subset argument. -/
theorem originalGood_subset_row_le_one {n k U Z A : ℕ}
    (code : (((Fin n × Fin k) ⊕ Fin U) ⊕ Fin Z) ≃ Fin A)
    (row : Fin A → ℝ) (h0 : ∀ g, 0 ≤ row g) (hMass : (∑ g, row g) = 1)
    (J : Finset (Fin n)) :
    (∑ g ∈ J, ∑ c : Fin k, row (code (.inl (.inl (g, c))))) ≤ 1 := by
  calc
    _ ≤ ∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c)))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ J
      · intro g _ _
        exact Finset.sum_nonneg (fun c _ => h0 _)
    _ ≤ 1 := originalGood_row_le_one code row h0 hMass

/-- One shared finite-sum proof bounds any selected population of L agents
per source type, on k copies of a source-good set J. -/
theorem population_mass_le {n k L : ℕ}
    (R : Fin n → Fin L → Fin n → Fin k → ℝ) (J N : Finset (Fin n))
    (hRow : ∀ i a, (∑ g ∈ J, ∑ c : Fin k, R i a g c) ≤ 1) :
    (∑ g ∈ J, ∑ c : Fin k, ∑ i ∈ N, ∑ a : Fin L, R i a g c) ≤
      (N.card : ℝ) * (L : ℝ) := by
  have hSwap :
      (∑ g ∈ J, ∑ c : Fin k, ∑ i ∈ N, ∑ a : Fin L, R i a g c) =
      (∑ i ∈ N, ∑ a : Fin L, ∑ g ∈ J, ∑ c : Fin k, R i a g c) := by
    calc
      _ = ∑ g ∈ J, ∑ i ∈ N, ∑ c : Fin k, ∑ a : Fin L, R i a g c := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
      _ = ∑ g ∈ J, ∑ i ∈ N, ∑ a : Fin L, ∑ c : Fin k, R i a g c := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i ∈ N, ∑ g ∈ J, ∑ a : Fin L, ∑ c : Fin k, R i a g c := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  rw [hSwap]
  calc
    _ ≤ ∑ i ∈ N, ∑ _a : Fin L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun a _ => hRow i a)
    _ = (N.card : ℝ) * (L : ℝ) := by simp

end FairDivision.FE.Hardness.CopyProjection
