import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixFaceScan
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonPartialMarginComplete

/-!
# Completeness of the full FE comparison-face scan

Every normalized bounded point with positive welfare weights has a complete
itemwise score-comparison signature. At full prefix length, every comparison
row is assigned, so the exact LP oracle accepts that signature. The
incremental scan therefore contains every face needed by the manuscript's
fixed-agent search.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- At full prefix length, every comparison row receives its numbered sign. -/
theorem comparisonPrefixPartialSign_full {n m : ℕ}
    (s : Fin (Fintype.card (ComparisonEquationRow n m)) → Ordering)
    (row : ComparisonEquationRow n m) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    comparisonPrefixPartialSign
      (Fintype.card (ComparisonEquationRow n m)) s row =
        some (s ((weakRowEquiv (ComparisonEquationRow n m)).symm row)) := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  let j : Fin (Fintype.card (ComparisonEquationRow n m)) :=
    (weakRowEquiv (ComparisonEquationRow n m)).symm row
  simp [comparisonPrefixPartialSign, j]
  simpa [ComparisonEquationRow, Fintype.card_prod] using j.isLt

/-- A real positive, normalized, anchored, bounded comparison point has its
complete sign pattern accepted by the exact full-prefix LP oracle. -/
theorem comparisonPrefixMarginFeasible_complete_real
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (α ξ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    comparisonPrefixMarginFeasible v anchor R
      (Fintype.card (ComparisonEquationRow n m))
      (fun j => comparisonFaceSign v α ξ
        (weakRowEquiv (ComparisonEquationRow n m) j)) = true := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  let H := Fintype.card (ComparisonEquationRow n m)
  let s : Fin H → Ordering := fun j =>
    comparisonFaceSign v α ξ
      (weakRowEquiv (ComparisonEquationRow n m) j)
  have hmatch : ∀ row sign,
      comparisonPrefixPartialSign H s row = some sign →
        comparisonFaceSign v α ξ row = sign := by
    intro row sign hs
    rw [comparisonPrefixPartialSign_full s row] at hs
    have hrow :
        s ((weakRowEquiv (ComparisonEquationRow n m)).symm row) =
          comparisonFaceSign v α ξ row := by
      simp [s]
    simpa [hrow] using hs
  obtain ⟨x, hx⟩ :=
    comparisonPartialMarginSearch_complete_of_positive_real_point
      v anchor R (comparisonPrefixPartialSign H s)
      α ξ hpositive hsum hanchor hbox hmatch
  change (comparisonPartialMarginSearch v anchor R
    (comparisonPrefixPartialSign H s)).isSome = true
  rw [hx]
  rfl

/-- The concrete incremental scan includes every full positive bounded FE
comparison face. -/
theorem comparisonPrefixFaceScan_complete_real
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (α ξ : Fin n → ℝ)
    (hpositive : ∀ i, 0 < α i)
    (hsum : ∑ i : Fin n, α i = 1)
    (hanchor : ξ anchor = 0)
    (hbox : ∀ i, |ξ i| ≤ (R : ℝ)) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    (fun j : Fin (Fintype.card (ComparisonEquationRow n m)) =>
      comparisonFaceSign v α ξ
        (weakRowEquiv (ComparisonEquationRow n m) j)) ∈
      ternaryPrefixScan (comparisonPrefixMarginFeasible v anchor R)
        (Fintype.card (ComparisonEquationRow n m)) := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  rw [mem_comparisonPrefixFaceScan_iff]
  exact comparisonPrefixMarginFeasible_complete_real
    v anchor R α ξ hpositive hsum hanchor hbox

/-- A retained full prefix has an exact rational LP witness with positive
normalized weights and precisely the advertised comparison signs. -/
theorem comparisonPrefixFaceScan_sound_witness
    {n m : ℕ} (v : Fin n → Fin m → ℚ) (anchor : Fin n) (R : ℚ)
    (s : Fin (Fintype.card (ComparisonEquationRow n m)) → Ordering)
    (hs : s ∈ ternaryPrefixScan (comparisonPrefixMarginFeasible v anchor R)
      (Fintype.card (ComparisonEquationRow n m))) :
    letI : LinearOrder (ComparisonEquationRow n m) :=
      finiteEncodingLinearOrder _
    ∃ x : ComparisonMarginColumn n anchor → ℚ,
      comparisonPrefixMarginSearch v anchor R
        (Fintype.card (ComparisonEquationRow n m)) s = some x ∧
      (∀ i : Fin n, 0 < x (.inl (.inl i))) ∧
      (∑ i : Fin n, x (.inl (.inl i))) = 1 ∧
      (∀ row : ComparisonEquationRow n m,
        comparisonFaceSign v
          (realWeightsOfComparisonPoint anchor (comparisonMarginPoint x))
          (realPotentialsOfComparisonPoint anchor (comparisonMarginPoint x)) row =
        s ((weakRowEquiv (ComparisonEquationRow n m)).symm row)) := by
  letI : LinearOrder (ComparisonEquationRow n m) :=
    finiteEncodingLinearOrder _
  have hfeasible :=
    (mem_comparisonPrefixFaceScan_iff v anchor R _ s).1 hs
  cases hsearch : comparisonPrefixMarginSearch v anchor R
      (Fintype.card (ComparisonEquationRow n m)) s with
  | none =>
      simp [comparisonPrefixMarginFeasible, hsearch] at hfeasible
  | some x =>
      have hsound := comparisonPartialMarginSearch_sound v anchor R
        (comparisonPrefixPartialSign
          (Fintype.card (ComparisonEquationRow n m)) s) x hsearch
      refine ⟨x, rfl, hsound.1, hsound.2.1, ?_⟩
      intro row
      exact comparisonPartialMarginSearch_assigned_faceSign v anchor R
        (comparisonPrefixPartialSign
          (Fintype.card (ComparisonEquationRow n m)) s) x hsearch
        row (s ((weakRowEquiv (ComparisonEquationRow n m)).symm row))
        (comparisonPrefixPartialSign_full s row)

end FairDivision.FE
