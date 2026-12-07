import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Regions.ComparisonEquationMatrix
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic

/-! The original physical comparison alphabets and their completeness
proofs, shared by canonical minor enumeration and exact LP indices. -/

set_option autoImplicit false

namespace FairDivision.FE

/-- All ordered pairs of distinct agents with the smaller agent first. -/
def sparseFEAgentPairAlphabet (n : ℕ) :
    List {ij : Fin n × Fin n // ij.1 < ij.2} :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j =>
      if h : i < j then some ⟨(i, j), h⟩ else none

/-- All comparison-matrix rows in a concrete bounded-loop order. -/
def sparseFERowAlphabet (n m : ℕ) :
    List (ComparisonEquationRow n m) :=
  (List.finRange m).flatMap fun g =>
    (sparseFEAgentPairAlphabet n).map fun ij => (g, ij)

/-- All comparison-matrix columns in a concrete bounded-loop order. -/
def sparseFEColumnAlphabet {n : ℕ} (anchor : Fin n) :
    List (ComparisonEquationColumn n anchor) :=
  (List.finRange n).map Sum.inl ++
    (List.finRange n).filterMap fun i =>
      if h : i ≠ anchor then some (Sum.inr ⟨i, h⟩) else none

theorem mem_sparseFEAgentPairAlphabet {n : ℕ}
    (ij : {ij : Fin n × Fin n // ij.1 < ij.2}) :
    ij ∈ sparseFEAgentPairAlphabet n := by
  rcases ij with ⟨⟨i, j⟩, hij⟩
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, by simp, ?_⟩
  simp [hij]

theorem mem_sparseFERowAlphabet {n m : ℕ}
    (r : ComparisonEquationRow n m) :
    r ∈ sparseFERowAlphabet n m := by
  rcases r with ⟨g, ij⟩
  apply List.mem_flatMap.mpr
  refine ⟨g, by simp, ?_⟩
  exact List.mem_map.mpr
    ⟨ij, mem_sparseFEAgentPairAlphabet ij, rfl⟩

theorem mem_sparseFEColumnAlphabet {n : ℕ} (anchor : Fin n)
    (c : ComparisonEquationColumn n anchor) :
    c ∈ sparseFEColumnAlphabet anchor := by
  rcases c with i | ⟨i, hi⟩
  · apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  · apply List.mem_append.mpr
    right
    apply List.mem_filterMap.mpr
    refine ⟨i, by simp, ?_⟩
    simp [hi]

end FairDivision.FE
