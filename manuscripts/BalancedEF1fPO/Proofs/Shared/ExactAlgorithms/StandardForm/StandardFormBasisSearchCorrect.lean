import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisSearch

/-!
# Correctness of the finite rational basis scan

The search is sound for every rational equality system. If its columns span
the row space, it is also complete, by the basic-feasible-point reduction and
full-basis extension. The slack-augmented inequality systems used in FE have
the spanning property because they include an identity block.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A Boolean-or fold accepts exactly when some member accepts. -/
theorem standardBasisFold_eq_true_iff {α : Type*}
    (s : Finset α) (f : α → Bool) :
    s.fold Bool.or false f = true ↔ ∃ a ∈ s, f a = true := by
  have h := Finset.fold_op_rel_iff_or
    (op := Bool.or) (b := false) (f := f) (s := s)
    (r := fun _ y : Bool => y = true) (c := true)
    (by intro x y z; cases y <;> cases z <;> simp)
  simpa using h

/-- The Boolean test exactly expresses nonnegative feasibility of its
Cramer candidate. -/
theorem standardBasisAccepted_iff {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c)) :
    standardBasisAccepted A b S = true ↔
      ∃ hcard : S.card = r,
        (∀ j, 0 ≤ standardBasisCramerCandidate A b S hcard j) ∧
        (standardRestrictedMatrix A S).mulVec
          (standardBasisCramerCandidate A b S hcard) = b := by
  classical
  by_cases h : S.card = r
  · simp [standardBasisAccepted, h, Bool.and_eq_true]
  · simp [standardBasisAccepted, h]

/-- Any accepted basis yields a standard-form feasible vector. -/
theorem standardBasisAccepted_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin c))
    (hacc : standardBasisAccepted A b S = true) :
    ∃ x : Fin c → ℚ, StandardFeasible A b x := by
  obtain ⟨hcard, hnonneg, heq⟩ :=
    (standardBasisAccepted_iff A b S).mp hacc
  let z := standardBasisCramerCandidate A b S hcard
  refine ⟨standardExtendZero S z, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ S
    · simpa [standardExtendZero, hj, z] using hnonneg ⟨j, hj⟩
    · simp [standardExtendZero, hj]
  · rw [standardRestricted_mulVec]
    exact heq

/-- The finite scan is sound for every rational equality system. -/
theorem standardBasisFeasibilitySearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (hsearch : standardBasisFeasibilitySearch A b = true) :
    ∃ x : Fin c → ℚ, StandardFeasible A b x := by
  unfold standardBasisFeasibilitySearch at hsearch
  obtain ⟨S, _, hacc⟩ :=
    (standardBasisFold_eq_true_iff
      ((Finset.univ : Finset (Fin c)).powersetCard r)
      (standardBasisAccepted A b)).mp hsearch
  exact standardBasisAccepted_sound A b S hacc

/-- The finite scan is complete when the columns span the row space. -/
theorem standardBasisFeasibilitySearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y) :
    standardBasisFeasibilitySearch A b = true := by
  classical
  obtain ⟨S, z, hcard, hLI, hnonneg, heq⟩ :=
    exists_full_basis_feasible_of_span A b hspan y hy
  have hcandidate : standardBasisCramerCandidate A b S hcard = z :=
    standardBasisCramerCandidate_eq_of_feasible A b S hcard hLI z heq
  have hacc : standardBasisAccepted A b S = true :=
    (standardBasisAccepted_iff A b S).mpr
      ⟨hcard, by simpa [hcandidate] using hnonneg,
        by simpa [hcandidate] using heq⟩
  unfold standardBasisFeasibilitySearch
  apply (standardBasisFold_eq_true_iff
    ((Finset.univ : Finset (Fin c)).powersetCard r)
    (standardBasisAccepted A b)).mpr
  refine ⟨S, ?_, hacc⟩
  exact Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ S, hcard⟩

end FairDivision.FE
