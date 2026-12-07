import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedWeakReducedObjective

/-!
# Basis origin of every returned boxed reduced-search witness

A positive-margin result is decoded from one member of the finite feasible
basis list. Its original-variable coordinate is either a selected Cramer
coordinate or exactly zero before the lower box endpoint is added. This is
structural information for output-size accounting, not a list traversal cost.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- In a reduced boxed basis, a shifted original coordinate is the selected
Cramer value when its column is present and zero otherwise. -/
theorem boxedReducedBasis_variable_or_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c)
    (j : Fin c) :
    (standardExtendZero S
      (boxedReducedBasisCandidate A b lo hi S hcard))
        ((boxedWeakColumnFinEquiv r c).symm (.inl j)) =
      if h : j ∈ boxedBasisVariableColumns S then
        boxedReducedVariableCandidate A b lo hi S hcard ⟨j, h⟩
      else 0 := by
  by_cases hj : j ∈ boxedBasisVariableColumns S
  · have hS : (boxedWeakColumnFinEquiv r c).symm (.inl j) ∈ S := by
      simpa [boxedBasisVariableColumns] using hj
    have hval :
        ((boxedBasisSplitEquiv S).symm (.inl (⟨j, hj⟩ :
          boxedBasisVariableColumns S))).val =
            (boxedWeakColumnFinEquiv r c).symm (.inl j) := by
      rfl
    rw [dif_pos hj, ← hval]
    simp [standardExtendZero, boxedReducedBasisCandidate]
  · have hS : (boxedWeakColumnFinEquiv r c).symm (.inl j) ∉ S := by
      simpa [boxedBasisVariableColumns] using hj
    simp [standardExtendZero, hS, hj]

/-- A member of the feasible reduced list is the zero extension of one
explicit full basis candidate. -/
theorem boxedReducedFeasibleList_mem_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (z : Fin (c + (r + c)) → ℚ)
    (hz : z ∈ boxedReducedFeasibleList A b lo hi) :
    ∃ (S : Finset (Fin (c + (r + c))))
      (hcard : S.card = r + c),
      z = standardExtendZero S
        (boxedReducedBasisCandidate A b lo hi S hcard) := by
  obtain ⟨T, _, hT⟩ := List.mem_filterMap.mp hz
  unfold boxedReducedBasisCandidate? at hT
  split_ifs at hT with hcard hacc
  · exact ⟨ofColex T, hcard, by simpa using hT.symm⟩

/-- Every successful reduced positive-margin search returns the decoding
of one enumerated basis candidate. -/
theorem boxedReducedPositiveMarginSearch_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c)
    (x : Fin c → ℚ)
    (hx : boxedReducedPositiveMarginSearch A b lo hi margin = some x) :
    ∃ (S : Finset (Fin (c + (r + c))))
      (hcard : S.card = r + c),
      x = boxedWeakSlackDecode lo
        ((standardExtendZero S
          (boxedReducedBasisCandidate A b lo hi S hcard)) ∘
          (boxedWeakColumnFinEquiv r c).symm) := by
  unfold boxedReducedPositiveMarginSearch at hx
  cases hbest : (boxedReducedFeasibleList A b lo hi).argmax
      (standardObjective (boxedWeakMarginCost margin)) with
  | none => simp [hbest] at hx
  | some z =>
      by_cases hpos : 0 < standardObjective (boxedWeakMarginCost margin) z
      · have hxz : boxedWeakSlackDecode lo
            (z ∘ (boxedWeakColumnFinEquiv r c).symm) = x := by
          simpa [hbest, hpos] using hx
        have hzmem : z ∈ boxedReducedFeasibleList A b lo hi :=
          List.argmax_mem hbest
        obtain ⟨S, hcard, rfl⟩ :=
          boxedReducedFeasibleList_mem_basis A b lo hi z hzmem
        exact ⟨S, hcard, hxz.symm⟩
      · simp [hbest, hpos] at hx

end FairDivision.FE
