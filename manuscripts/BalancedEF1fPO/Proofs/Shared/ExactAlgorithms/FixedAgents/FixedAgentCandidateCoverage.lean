import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentSupportedRecovery

/-!
# Coverage of a finite arrangement-face candidate list

This module composes the support-family witness with any finite family of
recipient sets that covers all positive-weight comparison faces. The
arrangement traversal, face-count bound, rational tests, and search cost
are separate algorithmic obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Enumerate all item-to-agent assignments supported by one of the listed
recipient-set families. -/
def candidateAssignments {n m : ℕ}
    (faces : Finset (Fin m → Finset (Fin n))) :
    Finset (Fin m → Fin n) :=
  faces.biUnion supportedAssignments

/-- Any supported assignment from a listed face occurs in the candidate set. -/
theorem mem_candidateAssignments_of_supported {n m : ℕ}
    (faces : Finset (Fin m → Finset (Fin n)))
    (T : Fin m → Finset (Fin n)) (A : Fin m → Fin n)
    (hT : T ∈ faces) (hA : A ∈ supportedAssignments T) :
    A ∈ candidateAssignments faces := by
  exact Finset.mem_biUnion.mpr ⟨T, hT, hA⟩

/-- A finite face family covering all positive-weight argmax patterns
contains every positive-support witness, regardless of the property that
witness satisfies. -/
theorem exists_candidate_of_supported_witness {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (faces : Finset (Fin m → Finset (Fin n)))
    (P : BalancedAllocation n m → Prop)
    (hcover : ∀ (α ξ : Fin n → ℝ), (∀ i, 0 < α i) →
      realMaximizingAgents w α ξ ∈ faces)
    (hwitness : ∃ A : BalancedAllocation n m,
      ∃ α ξ : Fin n → ℝ,
        (∀ i, 0 < α i) ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) ∧
        P A) :
    ∃ A : BalancedAllocation n m,
      A.1 ∈ candidateAssignments faces ∧ P A := by
  obtain ⟨A, α, ξ, hpos, hsupport, hP⟩ := hwitness
  refine ⟨A, ?_, hP⟩
  exact mem_candidateAssignments_of_supported faces
    (realMaximizingAgents w α ξ) A.1
    (hcover α ξ hpos) hsupport

/-- Once every listed face has the manuscript's few-ties bound, the total
candidate count is at most the face count times `2^(2n−2)`. -/
theorem candidateAssignments_card_le {n m : ℕ}
    (faces : Finset (Fin m → Finset (Fin n)))
    (hne : ∀ T ∈ faces, ∀ g, (T g).Nonempty)
    (hsparse : ∀ T ∈ faces,
      (∑ g : Fin m, ((T g).card - 1)) ≤ 2 * n - 2) :
    (candidateAssignments faces).card ≤
      faces.card * 2 ^ (2 * n - 2) := by
  exact Finset.card_biUnion_le_card_mul faces supportedAssignments
    (2 ^ (2 * n - 2))
    (fun T hT => supportedAssignments_card_le_of_sparse T
      (hne T hT) (hsparse T hT))

end FairDivision.FE
