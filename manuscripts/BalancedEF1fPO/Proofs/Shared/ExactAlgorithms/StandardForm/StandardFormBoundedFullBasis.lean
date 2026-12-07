import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBoundedBasic
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormFeasibleBasis

/-!
# Objective-preserving full bases in bounded rational programs

Starting from a bounded feasible standard-form program, support reduction
preserves a chosen objective threshold. The independent positive-support
columns then extend to a full row basis. The extension adds only zero
coordinates, so the objective threshold is preserved exactly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Every feasible point of a bounded full-row-rank rational standard-form
program has a full-basis feasible representative with at least its objective. -/
theorem exists_full_basis_objective_ge_of_bounded {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (B : ℚ)
    (hbounded : ∀ z : Fin c → ℚ,
      StandardFeasible A b z → ∀ j, z j ≤ B) :
    ∃ (S : Finset (Fin c)) (z : S → ℚ),
      S.card = r ∧
      LinearIndependent ℚ (standardRestrictedMatrix A S).col ∧
      (∀ j, 0 ≤ z j) ∧
      (standardRestrictedMatrix A S).mulVec z = b ∧
      standardObjective cost y ≤
        standardObjective cost (standardExtendZero S z) := by
  classical
  obtain ⟨x, hx, hbasic, hobj⟩ :=
    exists_basic_standard_solution_objective_ge_of_bounded
      A b cost y hy B hbounded
  let S₀ := standardPositiveSupport x
  have hLI₀ : LinearIndependent ℚ (standardRestrictedMatrix A S₀).col :=
    Matrix.mulVec_injective_iff.mp
      (basic_restricted_mulVec_injective A x hbasic)
  have hcol₀ : (standardRestrictedMatrix A S₀).col =
      ((S₀ : Set (Fin c)).domRestrict A.col) := by
    funext j i
    rfl
  have hLIon : LinearIndepOn ℚ A.col (S₀ : Set (Fin c)) := by
    rw [hcol₀] at hLI₀
    exact hLI₀
  obtain ⟨S, hS₀, hcard, hLIS⟩ :=
    exists_full_column_basis_of_independent_support A S₀ hLIon hspan
  let z : S → ℚ := fun j => x j.val
  have hnonneg : ∀ j, 0 ≤ z j := fun j => hx.1 j.val
  have hext : standardExtendZero S z = x := by
    funext j
    by_cases hj : j ∈ S
    · simp [standardExtendZero, hj, z]
    · have hnpos : ¬0 < x j := by
        intro hpos
        apply hj
        apply hS₀
        simp [S₀, standardPositiveSupport, hpos]
      have hxzero : x j = 0 :=
        le_antisymm (le_of_not_gt hnpos) (hx.1 j)
      simp [standardExtendZero, hj, hxzero]
  refine ⟨S, z, hcard, hLIS, hnonneg, ?_, ?_⟩
  · rw [← standardRestricted_mulVec A S z, hext]
    exact hx.2
  · simpa [hext] using hobj

end FairDivision.FE
