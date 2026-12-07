import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.RealComparisonKernelObstruction
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.MaximizerTiePairs
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationEvaluation

/-!
# Few ties for real supporting weights

This is the mathematical conclusion of the manuscript's generic-minor
perturbation: a rational valuation table with the generic minor pattern
has at most `2n−2` additional maximizing recipients, even when the
supporting weights and row potentials are arbitrary real numbers.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- A comparison vector with welfare weights `α` and anchored row potentials
`ξᵢ−ξ_anchor`. -/
def realComparisonParameters {n : ℕ} (anchor : Fin n)
    (α ξ : Fin n → ℝ) : ComparisonEquationColumn n anchor → ℝ
  | Sum.inl i => α i
  | Sum.inr i => ξ i.1 - ξ anchor

private theorem realComparisonPotential_eq {n : ℕ} (anchor : Fin n)
    (α ξ : Fin n → ℝ) (i : Fin n) :
    comparisonPotential anchor (realComparisonParameters anchor α ξ) i =
      ξ i - ξ anchor := by
  by_cases hi : i = anchor
  · subst i
    simp [comparisonPotential]
  · simp [comparisonPotential, realComparisonParameters, hi]

/-- Equal adjusted scores on each item yield the selected comparison
matrix's kernel equation. -/
theorem real_comparison_parameters_in_selected_kernel
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (v : Fin n → Fin m → ℚ) (α ξ : Fin n → ℝ)
    (htie : ∀ g i j, (i, g) ∈ E → (j, g) ∈ E →
      α i * (v i g : ℝ) - ξ i = α j * (v j g : ℝ) - ξ j) :
    ((comparisonEquationMatrix (fun i g => (v i g : ℝ)) anchor).submatrix
      (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
      id) *ᵥ realComparisonParameters anchor α ξ = 0 := by
  classical
  funext row
  have hr := (mem_selectedComparisonRows_iff E row.1).mp row.2
  have hscore := htie row.1.1 row.1.2.1.1 row.1.2.1.2 hr.1 hr.2
  have hfull :
      (comparisonEquationMatrix (fun i g => (v i g : ℝ)) anchor *ᵥ
        realComparisonParameters anchor α ξ) row.1 = 0 := by
    rw [comparisonEquationMatrix_mulVec_apply]
    rw [realComparisonPotential_eq, realComparisonPotential_eq]
    dsimp [realComparisonParameters]
    linear_combination hscore
  simpa [Matrix.mulVec_apply_eq_sum, Matrix.submatrix] using hfull

/-- Any nonempty family of itemwise tied maximizing sets under strictly
positive real supporting weights has at most `2n−2` extra choices. -/
theorem real_supported_tie_extra_choices_le
    {n m : ℕ} (anchor : Fin n)
    (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (α ξ : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty)
    (htie : ∀ g i j, i ∈ T g → j ∈ T g →
      α i * (v i g : ℝ) - ξ i = α j * (v j g : ℝ) - ξ j) :
    (∑ g : Fin m, ((T g).card - 1)) ≤ 2 * n - 2 := by
  classical
  let E := maximizerTiePairs T
  have hE : ∀ g : Fin m, ∃ i : Fin n, (i, g) ∈ E :=
    maximizerTiePairs_covers_items T hne
  let base := selectedComparisonBase E hE
  have hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E := by
    intro g _
    exact selectedComparisonBase_mem E hE g
  have htieE : ∀ g i j, (i, g) ∈ E → (j, g) ∈ E →
      α i * (v i g : ℝ) - ξ i = α j * (v j g : ℝ) - ξ j := by
    intro g i j hi hj
    exact htie g i j
      ((mem_maximizerTiePairs_iff T (i, g)).mp hi)
      ((mem_maximizerTiePairs_iff T (j, g)).mp hj)
  have hcard : E.card ≤ m + 2 * (n - 1) := by
    by_contra hnot
    have hlarge : m + 2 * (n - 1) < E.card := by omega
    obtain ⟨i, hi⟩ := selected_real_kernel_has_zero_weight
      anchor E base hbase hlarge v hv
      (realComparisonParameters anchor α ξ)
      (real_comparison_parameters_in_selected_kernel anchor E v α ξ htieE)
    have hpos := hα i
    simp only [realComparisonParameters] at hi
    exact (ne_of_gt hpos) hi
  exact extra_choices_le_of_tie_pair_card_le T hne hcard

/-- The corresponding family of supported integral assignments has the
manuscript's `2^(2n−2)` bound. -/
theorem real_supported_assignments_card_le
    {n m : ℕ} (anchor : Fin n)
    (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v)
    (α ξ : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (T : Fin m → Finset (Fin n))
    (hne : ∀ g, (T g).Nonempty)
    (htie : ∀ g i j, i ∈ T g → j ∈ T g →
      α i * (v i g : ℝ) - ξ i = α j * (v j g : ℝ) - ξ j) :
    (supportedAssignments T).card ≤ 2 ^ (2 * n - 2) := by
  apply supportedAssignments_card_le_of_sparse T hne
  exact real_supported_tie_extra_choices_le anchor v hv α ξ hα T hne htie

end FairDivision.FE
