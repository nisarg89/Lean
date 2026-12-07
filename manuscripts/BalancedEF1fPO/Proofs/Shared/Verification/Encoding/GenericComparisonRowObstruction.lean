import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericTieDifference
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix

/-!
# Selected comparison rows and the generic few-ties obstruction

For each item, choose one of its tied agents as a base.  The comparison
rows joining tied agents then contain all the itemwise difference equations.
The cardinal obstruction from `GenericTieDifference` applies directly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Comparison rows whose two agent-item pairs belong to `E`. -/
def selectedComparisonRows {n m : ℕ}
    (E : Finset (Fin n × Fin m)) :
    Finset (ComparisonEquationRow n m) := by
  classical
  exact Finset.univ.filter fun row =>
    (row.2.1.1, row.1) ∈ E ∧ (row.2.1.2, row.1) ∈ E

theorem mem_selectedComparisonRows_iff {n m : ℕ}
    (E : Finset (Fin n × Fin m)) (row : ComparisonEquationRow n m) :
    row ∈ selectedComparisonRows E ↔
      (row.2.1.1, row.1) ∈ E ∧ (row.2.1.2, row.1) ∈ E := by
  classical
  simp [selectedComparisonRows]

/-- Choose one tied agent for each item when every item is represented. -/
noncomputable def selectedComparisonBase
    {n m : ℕ} (E : Finset (Fin n × Fin m))
    (hE : ∀ g : Fin m, ∃ i : Fin n, (i, g) ∈ E) :
    Fin m → Fin n :=
  fun g => Classical.choose (hE g)

theorem selectedComparisonBase_mem
    {n m : ℕ} (E : Finset (Fin n × Fin m))
    (hE : ∀ g : Fin m, ∃ i : Fin n, (i, g) ∈ E) (g : Fin m) :
    (selectedComparisonBase E hE g, g) ∈ E :=
  Classical.choose_spec (hE g)

/-- The generic comparison equations on all selected rows force the
itemwise difference equations relative to an arbitrary tied base agent. -/
theorem generic_difference_of_selected_comparison_rows
    {n m : ℕ} (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (α ξ : Fin n → GenericValuationField (Fin n × Fin m))
    (hrows : ∀ row ∈ selectedComparisonRows E,
      α row.2.1.1 * genericValuation (row.2.1.1, row.1) -
        α row.2.1.2 * genericValuation (row.2.1.2, row.1) -
          ξ row.2.1.1 + ξ row.2.1.2 = 0) :
    ∀ ig ∈ E,
      α ig.1 * genericValuation ig -
        α (base ig.2) * genericValuation (base ig.2, ig.2) -
          ξ ig.1 + ξ (base ig.2) = 0 := by
  intro ig hig
  have hb : (base ig.2, ig.2) ∈ E :=
    hbase ig.2 ⟨ig.1, hig⟩
  rcases lt_trichotomy ig.1 (base ig.2) with hlt | heq | hgt
  · let row : ComparisonEquationRow n m :=
      (ig.2, ⟨(ig.1, base ig.2), hlt⟩)
    have hr : row ∈ selectedComparisonRows E := by
      exact (mem_selectedComparisonRows_iff E row).2 ⟨hig, hb⟩
    have h := hrows row hr
    dsimp [row] at h
    exact h
  · rw [← heq]
    ring
  · let row : ComparisonEquationRow n m :=
      (ig.2, ⟨(base ig.2, ig.1), hgt⟩)
    have hr : row ∈ selectedComparisonRows E := by
      exact (mem_selectedComparisonRows_iff E row).2 ⟨hb, hig⟩
    have h := hrows row hr
    dsimp [row] at h
    linear_combination -h

/-- A selected-row system over independent valuation variables with
nonzero weights has at most `m + 2(n−1)` tight pairs. -/
theorem generic_tied_pair_card_le_of_selected_comparison_rows
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (α ξ : Fin n → GenericValuationField (Fin n × Fin m))
    (hα : ∀ i, α i ≠ 0)
    (hrows : ∀ row ∈ selectedComparisonRows E,
      α row.2.1.1 * genericValuation (row.2.1.1, row.1) -
        α row.2.1.2 * genericValuation (row.2.1.2, row.1) -
          ξ row.2.1.1 + ξ row.2.1.2 = 0) :
    E.card ≤ m + 2 * (n - 1) := by
  apply generic_tied_pair_card_le_of_difference anchor E base α ξ hα
  exact generic_difference_of_selected_comparison_rows E base hbase α ξ hrows

end FairDivision.FE
