import FairDivision.Finite.ExactFairness.SupportedTransportationCorrection

/-!
# Quantitative row correction in the original good coordinates

An allowed perfect matching gives allowed diagonal entries after column
reindexing. The matching-coordinate correction transports back to the
original good labels with the same row masses and entrywise L¹ cost.
-/

set_option autoImplicit false

namespace FairDivision.Finite

/-- A column-stochastic matrix on a bipartite support graph with an
allowed perfect matching admits a supported doubly stochastic
correction at cost at most `2n` times its initial row surplus. -/
theorem exists_supported_doublyStochastic_near {n : ℕ}
    (E : Fin n → Fin n → Prop) (f : Fin n ≃ Fin n)
    (hf : ∀ g, E (f g) g)
    (Y : Fin n → Fin n → ℝ)
    (hY : IsColumnStochastic Y) (hSupport : SupportedOn E Y) :
    ∃ Z : Fin n → Fin n → ℝ,
      IsColumnStochastic Z ∧ SupportedOn E Z ∧
      (∀ i, rowMass Z i = 1) ∧
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) ≤
        2 * n * (∑ i : Fin n, rowSurplus Y i) := by
  classical
  let K := matchingColumnReindex f Y
  let E' : Fin n → Fin n → Prop := fun i j => E i (f.symm j)
  have hK : IsColumnStochastic K :=
    matchingColumnReindex_columnStochastic f Y hY
  have hKsupport : SupportedOn E' K :=
    matchingColumnReindex_supported E f Y hSupport
  have hdiag : ∀ j, E' j j :=
    matchingColumnReindex_diagonalAllowed E f hf
  obtain ⟨W, hW, hWsupport, hWrow, hWl1⟩ :=
    exists_supported_rowCorrection E' hdiag K hK hKsupport
  let Z : Fin n → Fin n → ℝ := fun i g => W i (f g)
  have hZcol : IsColumnStochastic Z := by
    constructor
    · intro i g
      exact hW.1 i (f g)
    · intro g
      exact hW.2 (f g)
  have hZsupport : SupportedOn E Z := by
    intro i g hnonzero
    have h := hWsupport i (f g) hnonzero
    simpa [E'] using h
  have hZrow : ∀ i, rowMass Z i = 1 := by
    intro i
    have hsum : rowMass Z i = rowMass W i := by
      unfold rowMass Z
      exact Equiv.sum_comp f (fun j => W i j)
    rw [hsum]
    exact hWrow i
  have hsurplus : ∀ i, rowSurplus K i = rowSurplus Y i := by
    intro i
    simp [rowSurplus, K, matchingColumnReindex_rowMass]
  have hl1eq :
      (∑ i : Fin n, ∑ g : Fin n, |Z i g - Y i g|) =
        ∑ i : Fin n, ∑ j : Fin n, |W i j - K i j| := by
    apply Finset.sum_congr rfl
    intro i _
    simpa [Z, K, matchingColumnReindex] using
      (Equiv.sum_comp f
        (fun j : Fin n => |W i j - Y i (f.symm j)|))
  refine ⟨Z, hZcol, hZsupport, hZrow, ?_⟩
  rw [hl1eq]
  have hsurplusSum :
      (∑ i : Fin n, rowSurplus K i) =
        ∑ i : Fin n, rowSurplus Y i := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsurplus i
  rw [← hsurplusSum]
  exact hWl1

end FairDivision.Finite
