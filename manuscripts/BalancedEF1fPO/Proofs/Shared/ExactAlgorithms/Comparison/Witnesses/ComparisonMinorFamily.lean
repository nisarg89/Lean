import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationDegree
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FiniteCoordinateRationalGrid

/-!
# The finite family of all FE comparison minors

For the few-ties perturbation it is enough to preserve all nonzero square
minors of size at most the number of columns. Larger minors vanish because
their selected column map repeats an index. The following finite index type
includes arbitrary row and column selections, including repetitions; zero
polynomials are filtered out before grid avoidance.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every square selection up to the number of comparison-matrix columns. -/
abbrev ComparisonMinorSelection (n m : ℕ) (anchor : Fin n) :=
  Σ t : Fin (Fintype.card (ComparisonEquationColumn n anchor) + 1),
    (Fin t.1 → ComparisonEquationRow n m) ×
      (Fin t.1 → ComparisonEquationColumn n anchor)

/-- Determinant polynomial selected by a bounded row and column tuple. -/
noncomputable def genericComparisonMinorPolynomial {n m : ℕ} (anchor : Fin n)
    (s : ComparisonMinorSelection n m anchor) :
    MvPolynomial (Fin n × Fin m) ℚ :=
  ((genericComparisonEquationMatrix n m anchor).submatrix s.2.1 s.2.2).det

/-- The finite collection of nonzero determinant polynomials whose
specializations the grid construction must preserve. -/
noncomputable def nonzeroComparisonMinorSelections {n m : ℕ}
    (anchor : Fin n) : Finset (ComparisonMinorSelection n m anchor) := by
  classical
  exact Finset.univ.filter (fun s =>
    genericComparisonMinorPolynomial anchor s ≠ 0)

/-- Every selected comparison minor is at most linear in each valuation
coordinate. -/
theorem genericComparisonMinorPolynomial_degreeOf_le_one
    {n m : ℕ} (anchor : Fin n)
    (s : ComparisonMinorSelection n m anchor)
    (x : Fin n × Fin m) :
    (genericComparisonMinorPolynomial anchor s).degreeOf x ≤ 1 := by
  exact genericComparisonEquationMinor_degreeOf_le_one anchor x s.2.1 s.2.2

/-- There is a nearby rational valuation table at which all generically
nonzero bounded comparison minors remain nonzero. The coordinate grid has
`P+1` points, where `P` is the number of selected nonzero minors. -/
theorem exists_nearby_rational_preserving_comparison_minor_family
    {n m : ℕ} (anchor : Fin n) (v : Fin n × Fin m → ℚ)
    (η : ℚ) (hη : 0 < η) :
    ∃ w : Fin n × Fin m → ℚ,
      (∀ x, |w x - v x| ≤ η) ∧
      ∀ s : ComparisonMinorSelection n m anchor,
        genericComparisonMinorPolynomial anchor s ≠ 0 →
        MvPolynomial.eval w (genericComparisonMinorPolynomial anchor s) ≠ 0 := by
  classical
  let I : Finset (ComparisonMinorSelection n m anchor) :=
    nonzeroComparisonMinorSelections anchor
  have hI : ∀ s ∈ I, genericComparisonMinorPolynomial anchor s ≠ 0 := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  obtain ⟨w, hnear, hnonzero⟩ :=
    exists_nearby_rational_polynomial_perturbation_fintype I
      (genericComparisonMinorPolynomial anchor) hI v η hη 1
      (fun s _ x => genericComparisonMinorPolynomial_degreeOf_le_one anchor s x)
  refine ⟨w, hnear, ?_⟩
  intro s hs
  apply hnonzero s
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩

/-- All square comparison minors retain their generic zero/nonzero pattern.
For sizes above the number of columns, both determinants vanish by a
repeated selected column. -/
theorem exists_nearby_rational_preserving_all_comparison_minors
    {n m : ℕ} (anchor : Fin n) (v : Fin n × Fin m → ℚ)
    (η : ℚ) (hη : 0 < η) :
    ∃ w : Fin n × Fin m → ℚ,
      (∀ x, |w x - v x| ≤ η) ∧
      ∀ (k : ℕ) (rows : Fin k → ComparisonEquationRow n m)
        (cols : Fin k → ComparisonEquationColumn n anchor),
        MvPolynomial.eval w
          (((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det) ≠ 0 ↔
        ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨w, hnear, hpreserve⟩ :=
    exists_nearby_rational_preserving_comparison_minor_family anchor v η hη
  refine ⟨w, hnear, ?_⟩
  intro k rows cols
  let C := Fintype.card (ComparisonEquationColumn n anchor)
  by_cases hlarge : C < k
  · have hcols : ¬ Function.Injective cols := by
      apply Fintype.not_injective_of_card_lt cols
      simpa only [Fintype.card_fin] using hlarge
    have hzero := det_submatrix_eq_zero_of_not_injective_cols
      (genericComparisonEquationMatrix n m anchor) rows cols hcols
    simp [hzero]
  · have hk : k ≤ C := Nat.le_of_not_gt hlarge
    let s : ComparisonMinorSelection n m anchor :=
      ⟨⟨k, Nat.lt_succ_of_le hk⟩, (rows, cols)⟩
    have hident : genericComparisonMinorPolynomial anchor s =
        ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det := rfl
    rw [← hident]
    constructor
    · intro heval hzero
      simp [hzero] at heval
    · intro hnonzero
      exact hpreserve s hnonzero

/-- In the concrete comparison matrix, every square minor has the same
zero/nonzero status as its independent-indeterminate counterpart. -/
theorem exists_nearby_rational_comparison_minor_pattern
    {n m : ℕ} (anchor : Fin n) (v : Fin n × Fin m → ℚ)
    (η : ℚ) (hη : 0 < η) :
    ∃ w : Fin n × Fin m → ℚ,
      (∀ x, |w x - v x| ≤ η) ∧
      ∀ (k : ℕ) (rows : Fin k → ComparisonEquationRow n m)
        (cols : Fin k → ComparisonEquationColumn n anchor),
        ((comparisonEquationMatrix (fun i g => w (i, g)) anchor).submatrix
          rows cols).det ≠ 0 ↔
        ((genericComparisonEquationMatrix n m anchor).submatrix rows cols).det ≠ 0 := by
  obtain ⟨w, hnear, hpattern⟩ :=
    exists_nearby_rational_preserving_all_comparison_minors anchor v η hη
  refine ⟨w, hnear, ?_⟩
  intro k rows cols
  rw [← genericComparisonEquationMinor_eval anchor (fun i g => w (i, g)) rows cols]
  exact hpattern k rows cols

end FairDivision.FE
