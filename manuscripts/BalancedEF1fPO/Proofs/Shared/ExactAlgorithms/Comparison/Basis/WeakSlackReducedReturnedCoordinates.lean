import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedWitness

/-!
# Coordinate origin of an exact reduced weak-system witness

A returned unrestricted coordinate is the difference of two signed
original-variable entries of one selected reduced basis. Each signed entry
is either a selected reduced Cramer coordinate or exactly zero. These facts
allow a later KKT-specific integer height bound to control the denominator
of the selected optimizer. This is a mathematical output-structure theorem,
not a runtime claim.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A selected signed original-variable coordinate is its Cramer value when
its column belongs to the basis and zero otherwise. -/
theorem weakReducedBasis_variable_or_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r)
    (j : Fin c ⊕ Fin c) :
    (standardExtendZero S
      (weakSlackReducedBasisCandidate A b S hcard))
        ((weakSlackFinEquiv r c).symm (.inl j)) =
      if h : j ∈ weakBasisVariableColumns S then
        weakSlackReducedVariableCandidate A b S hcard ⟨j, h⟩
      else 0 := by
  by_cases hj : j ∈ weakBasisVariableColumns S
  · have hS : (weakSlackFinEquiv r c).symm (.inl j) ∈ S := by
      simpa [weakBasisVariableColumns] using hj
    have hval :
        ((weakBasisSplitEquiv S).symm (.inl (⟨j, hj⟩ :
          weakBasisVariableColumns S))).val =
            (weakSlackFinEquiv r c).symm (.inl j) := by
      rfl
    rw [dif_pos hj, ← hval]
    simp [standardExtendZero, weakSlackReducedBasisCandidate]
  · have hS : (weakSlackFinEquiv r c).symm (.inl j) ∉ S := by
      simpa [weakBasisVariableColumns] using hj
    simp [standardExtendZero, hS, hj]

/-- Every successful exact reduced witness search returns the decoding
of one explicit selected basis candidate. -/
theorem weakReducedWitnessSearch_basis {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ)
    (hx : weakReducedWitnessSearch A b = some x) :
    ∃ (S : Finset (Fin (c + c + r)))
      (hcard : S.card = r),
      x = weakSlackDecode
        ((standardExtendZero S
          (weakSlackReducedBasisCandidate A b S hcard)) ∘
          (weakSlackFinEquiv r c).symm) := by
  unfold weakReducedWitnessSearch at hx
  cases hbase : weakSlackReducedWitnessSearch A b with
  | none => simp [hbase] at hx
  | some z =>
      have hxz : weakSlackDecode
          (z ∘ (weakSlackFinEquiv r c).symm) = x := by
        simpa [hbase] using hx
      obtain ⟨T, _, hT⟩ := List.exists_of_findSome?_eq_some hbase
      unfold weakSlackReducedBasisCandidate? at hT
      split_ifs at hT with hcard hacc
      · have hz : z = standardExtendZero (ofColex T)
            (weakSlackReducedBasisCandidate A b (ofColex T) hcard) := by
          simpa using hT.symm
        exact ⟨ofColex T, hcard, by simpa [hz] using hxz.symm⟩

/-- One returned coordinate is a difference of two selected Cramer values,
with either value replaced by zero when its signed column is absent. -/
theorem weakReducedWitnessSearch_coordinate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ)
    (hx : weakReducedWitnessSearch A b = some x)
    (j : Fin c) :
    ∃ (S : Finset (Fin (c + c + r)))
      (hcard : S.card = r),
      x j =
        (if h : (Sum.inl j : Fin c ⊕ Fin c) ∈ weakBasisVariableColumns S then
          weakSlackReducedVariableCandidate A b S hcard ⟨.inl j, h⟩
         else 0) -
        (if h : (Sum.inr j : Fin c ⊕ Fin c) ∈ weakBasisVariableColumns S then
          weakSlackReducedVariableCandidate A b S hcard ⟨.inr j, h⟩
         else 0) := by
  obtain ⟨S, hcard, hS⟩ :=
    weakReducedWitnessSearch_basis A b x hx
  refine ⟨S, hcard, ?_⟩
  have hj := congrFun hS j
  simp only [weakSlackDecode, Function.comp_apply] at hj
  rw [weakReducedBasis_variable_or_zero A b S hcard (.inl j),
    weakReducedBasis_variable_or_zero A b S hcard (.inr j)] at hj
  exact hj

end FairDivision.FE
