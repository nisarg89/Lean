import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentPotentialBox

/-!
# Candidate coverage in the bounded fixed-agent search region

The manuscript enumerates only comparison faces meeting a normalized
positive-weight simplex and an anchored potential box. This generic
composition shows why those restrictions still contain the quantitative
witness, once the arrangement traversal covers that region.
-/

set_option autoImplicit false

namespace FairDivision.FE

open FairDivision.Optimization

/-- Normalize the supporting potentials of a positive-weight witness,
without losing its fairness or efficiency property. -/
theorem exists_boxed_supported_witness {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ)
    (rho V : ℝ) (hrho : 0 ≤ rho)
    (hV : ∀ i g, |(w i g : ℝ)| ≤ V)
    (anchor : Fin n) (P : BalancedAllocation n m → Prop)
    (hwitness : ∃ A : BalancedAllocation n m,
      ∃ α ξ : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) ∧
        P A) :
    ∃ A : BalancedAllocation n m,
      ∃ α ζ : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        ζ anchor = 0 ∧
        (∀ i, |ζ i| ≤ 2 * V) ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ζ) ∧
        P A := by
  obtain ⟨A, α, ξ, hfloor, hsum, hsupport, hP⟩ := hwitness
  have hα0 (i : Fin n) : 0 ≤ α i := (hrho.trans (hfloor i))
  obtain ⟨ζ, hanchor, hbox, hsupport'⟩ :=
    exists_boxed_support_of_normalized_witness hn hmn w α ξ A.1 A.2
      hα0 hsum V hV hsupport anchor
  exact ⟨A, α, ζ, hfloor, hsum, hanchor, hbox, hsupport', hP⟩

/-- If the finite arrangement-face list covers the bounded normalized
search region, one enumerated assignment satisfies the desired property. -/
theorem exists_candidate_of_boxed_supported_witness {n m : ℕ}
    (hn : 0 < n) (hmn : n ≤ m)
    (w : Fin n → Fin m → ℚ)
    (rho V : ℝ) (hrho : 0 ≤ rho)
    (hV : ∀ i g, |(w i g : ℝ)| ≤ V)
    (anchor : Fin n) (faces : Finset (Fin m → Finset (Fin n)))
    (P : BalancedAllocation n m → Prop)
    (hcover : ∀ (α ζ : Fin n → ℝ),
      (∀ i, rho ≤ α i) →
      (∑ i : Fin n, α i) = 1 →
      ζ anchor = 0 →
      (∀ i, |ζ i| ≤ 2 * V) →
      realMaximizingAgents w α ζ ∈ faces)
    (hwitness : ∃ A : BalancedAllocation n m,
      ∃ α ξ : Fin n → ℝ,
        (∀ i, rho ≤ α i) ∧
        (∑ i : Fin n, α i) = 1 ∧
        A.1 ∈ supportedAssignments (realMaximizingAgents w α ξ) ∧
        P A) :
    ∃ A : BalancedAllocation n m,
      A.1 ∈ candidateAssignments faces ∧ P A := by
  obtain ⟨A, α, ζ, hfloor, hsum, hanchor, hbox, hsupport, hP⟩ :=
    exists_boxed_supported_witness hn hmn w rho V hrho hV anchor P
      hwitness
  refine ⟨A, ?_, hP⟩
  exact mem_candidateAssignments_of_supported faces
    (realMaximizingAgents w α ζ) A.1
    (hcover α ζ hfloor hsum hanchor hbox) hsupport

end FairDivision.FE
