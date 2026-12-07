import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericComparisonKernelObstruction
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonGenericRankTransport
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.KernelColumnRankDrop

/-!
# The generic weight-column rank drop survives rational specialization

The few-ties transcendence obstruction puts one fixed weight coordinate
outside the selected generic comparison kernel.  The column-deletion lemma
converts that condition to a strict rank drop.  Preserving all comparison
minors carries the strict rank drop to a nearby rational valuation table.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- For any oversized tied-pair set, the rational comparison matrix on its
selected difference rows has a weight column whose deletion lowers rank. -/
theorem exists_rational_weight_column_rank_drop
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (hlarge : m + 2 * (n - 1) < E.card)
    (v : Fin n → Fin m → ℚ)
    (hv : RealizesGenericComparisonMinorPattern anchor v) :
    ∃ i : Fin n,
      (((comparisonEquationMatrix v anchor).submatrix
        (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
        (Subtype.val : {c : ComparisonEquationColumn n anchor //
          c ≠ Sum.inl i} → ComparisonEquationColumn n anchor)).rank <
        ((comparisonEquationMatrix v anchor).submatrix
          (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
          id).rank) := by
  classical
  obtain ⟨i, hfixed⟩ :=
    exists_fixed_zero_weight_on_generic_comparison_kernel
      anchor E base hbase hlarge
  let c : ComparisonEquationColumn n anchor := Sum.inl i
  have hgen :
      ((selectedGenericComparisonMatrix anchor E).submatrix id
        (Subtype.val : {d : ComparisonEquationColumn n anchor // d ≠ c} →
          ComparisonEquationColumn n anchor)).rank <
        (selectedGenericComparisonMatrix anchor E).rank := by
    apply rank_delete_column_lt_of_kernel_coordinate_zero
    intro z hz
    exact hfixed z (LinearMap.mem_ker.mpr hz)
  have hfull := generic_comparison_rank_submatrix_eq_rational
    anchor v hv
    (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
    id
  have hdel := generic_comparison_rank_submatrix_eq_rational
    anchor v hv
    (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
    (Subtype.val : {d : ComparisonEquationColumn n anchor // d ≠ c} →
      ComparisonEquationColumn n anchor)
  refine ⟨i, ?_⟩
  have hgen' :
      ((comparisonEquationMatrix
        (fun a g => genericValuation (a, g)) anchor).submatrix
          (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
          (Subtype.val : {d : ComparisonEquationColumn n anchor // d ≠ c} →
            ComparisonEquationColumn n anchor)).rank <
        ((comparisonEquationMatrix
          (fun a g => genericValuation (a, g)) anchor).submatrix
            (Subtype.val : selectedComparisonRows E → ComparisonEquationRow n m)
            id).rank := by
    simpa [selectedGenericComparisonMatrix, Matrix.submatrix_submatrix] using hgen
  rw [hdel, hfull] at hgen'
  simpa [c] using hgen'

end FairDivision.FE
