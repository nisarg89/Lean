import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.GenericComparisonRowObstruction
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationEvaluation
import Mathlib.GroupTheory.CosetCover

/-!
# A fixed zero welfare-weight coordinate in the generic comparison kernel

For a tied-pair set larger than the generic parameter count, the selected
comparison equations have no solution with every welfare weight nonzero.
The finite-union theorem for vector subspaces upgrades this pointwise
statement to one fixed weight column that vanishes on the entire kernel.
-/

set_option autoImplicit false

namespace FairDivision.FE

open scoped Matrix

/-- The comparison matrix restricted to rows connecting pairs in `E`,
over the fraction field of independent valuation variables. -/
noncomputable def selectedGenericComparisonMatrix
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m)) :
    Matrix (selectedComparisonRows E)
      (ComparisonEquationColumn n anchor)
      (GenericValuationField (Fin n × Fin m)) :=
  (comparisonEquationMatrix
    (fun i g => genericValuation (i, g)) anchor).submatrix Subtype.val id

/-- Every selected-row kernel vector has a zero welfare-weight coordinate
when `E` exceeds the transcendence-degree bound. -/
theorem selected_generic_kernel_has_zero_weight
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (hlarge : m + 2 * (n - 1) < E.card)
    (z : ComparisonEquationColumn n anchor →
      GenericValuationField (Fin n × Fin m))
    (hz : selectedGenericComparisonMatrix anchor E *ᵥ z = 0) :
    ∃ i : Fin n, z (Sum.inl i) = 0 := by
  classical
  by_contra hnone
  have hα : ∀ i : Fin n, z (Sum.inl i) ≠ 0 := by
    intro i hi
    exact hnone ⟨i, hi⟩
  have hrows : ∀ row ∈ selectedComparisonRows E,
      z (Sum.inl row.2.1.1) * genericValuation (row.2.1.1, row.1) -
        z (Sum.inl row.2.1.2) * genericValuation (row.2.1.2, row.1) -
          comparisonPotential anchor z row.2.1.1 +
            comparisonPotential anchor z row.2.1.2 = 0 := by
    intro row hr
    have h := congrFun hz (⟨row, hr⟩ : selectedComparisonRows E)
    have hfull :
        (comparisonEquationMatrix
          (fun i g => genericValuation (i, g)) anchor *ᵥ z) row = 0 := by
      simpa [selectedGenericComparisonMatrix, Matrix.mulVec_eq_sum,
        Matrix.submatrix] using h
    simpa only [comparisonEquationMatrix_mulVec_apply] using hfull
  have hcard := generic_tied_pair_card_le_of_selected_comparison_rows
    anchor E base hbase (fun i => z (Sum.inl i))
    (comparisonPotential anchor z) hα hrows
  exact (Nat.not_le.mpr hlarge) hcard

/-- One weight column is zero on the entire generic selected-row kernel. -/
theorem exists_fixed_zero_weight_on_generic_comparison_kernel
    {n m : ℕ} (anchor : Fin n) (E : Finset (Fin n × Fin m))
    (base : Fin m → Fin n)
    (hbase : ∀ g, (∃ i, (i, g) ∈ E) → (base g, g) ∈ E)
    (hlarge : m + 2 * (n - 1) < E.card) :
    ∃ i : Fin n,
      ∀ z : ComparisonEquationColumn n anchor →
          GenericValuationField (Fin n × Fin m),
        z ∈ (selectedGenericComparisonMatrix anchor E).mulVecLin.ker →
          z (Sum.inl i) = 0 := by
  classical
  letI : Infinite (GenericValuationField (Fin n × Fin m)) :=
    Infinite.of_injective
      (algebraMap (MvPolynomial (Fin n × Fin m) ℚ)
        (GenericValuationField (Fin n × Fin m)))
      (IsFractionRing.injective
        (MvPolynomial (Fin n × Fin m) ℚ)
        (GenericValuationField (Fin n × Fin m)))
  let S := (selectedGenericComparisonMatrix anchor E).mulVecLin.ker
  let p : Fin n → Subspace (GenericValuationField (Fin n × Fin m)) S :=
    fun i =>
      { carrier := {z | z.1 (Sum.inl i) = 0}
        zero_mem' := by simp
        add_mem' := by
          intro z w hz hw
          change z.1 (Sum.inl i) = 0 at hz
          change w.1 (Sum.inl i) = 0 at hw
          change (z + w).1 (Sum.inl i) = 0
          simp [hz, hw]
        smul_mem' := by
          intro c z hz
          change z.1 (Sum.inl i) = 0 at hz
          change (c • z).1 (Sum.inl i) = 0
          simp [hz] }
  have hcover : (⋃ i, (p i : Set S)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    have hz : selectedGenericComparisonMatrix anchor E *ᵥ z.1 = 0 := by
      exact LinearMap.mem_ker.mp z.2
    obtain ⟨i, hi⟩ := selected_generic_kernel_has_zero_weight
      anchor E base hbase hlarge z.1 hz
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, htop⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  refine ⟨i, ?_⟩
  intro z hz
  have hmem : (⟨z, hz⟩ : S) ∈ p i := by
    rw [htop]
    trivial
  exact hmem

end FairDivision.FE
