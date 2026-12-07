import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisExtension

/-!
# Every feasible standard-form system has a feasible full basis

The support-reduction lemma and the independence-extension lemma combine into
an actual full row-size basis carrying a nonnegative feasible point. This is
the completeness theorem behind exact enumeration of the full bases of a
slack-augmented rational inequality system.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- If the columns span the row space, nonempty standard-form feasibility is
witnessed by a nonnegative solution supported on a full column basis. -/
theorem exists_full_basis_feasible_of_span {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y) :
    ∃ (S : Finset (Fin c)) (z : S → ℚ),
      S.card = r ∧
      LinearIndependent ℚ (standardRestrictedMatrix A S).col ∧
      (∀ j, 0 ≤ z j) ∧
      (standardRestrictedMatrix A S).mulVec z = b := by
  classical
  obtain ⟨x, hx, hbasic⟩ := exists_basic_standard_feasible A b y hy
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
  refine ⟨S, z, hcard, hLIS, hnonneg, ?_⟩
  rw [← standardRestricted_mulVec A S z, hext]
  exact hx.2

end FairDivision.FE
