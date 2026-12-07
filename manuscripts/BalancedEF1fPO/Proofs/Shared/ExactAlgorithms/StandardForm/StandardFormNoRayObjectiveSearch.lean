import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormStrictObjectiveSearch

/-!
# Objective search when nonnegative null rays are excluded

The bounded-system theorem can be used through its exact algebraic premise:
there is no nonzero coordinatewise nonnegative null vector. This premise is
particularly convenient for bounded-variable standard-form encodings: upper
bound rows force each primal direction to vanish, and then slack rows force
the remaining direction to vanish. No numeric common coordinate bound has
to be computed for the proof.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Excluding nonnegative null rays also excludes negative null rays and
therefore gives a positive and a negative coordinate in every nonzero null
direction. -/
theorem standardForm_mixed_null_of_no_nonnegative_null {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (hnoray : ∀ d : Fin c → ℚ, A.mulVec d = 0 →
      (∀ j, 0 ≤ d j) → d = 0) :
    ∀ d : Fin c → ℚ, A.mulVec d = 0 → d ≠ 0 →
      (∃ j, 0 < d j) ∧ (∃ j, d j < 0) := by
  intro d hd hne
  have hminus : ∃ j, d j < 0 := by
    by_contra hnot
    push_neg at hnot
    exact hne (hnoray d hd hnot)
  have hdneg : A.mulVec (-d) = 0 := by
    calc
      A.mulVec (-d) = A.mulVec ((-1 : ℚ) • d) := by simp
      _ = (-1 : ℚ) • A.mulVec d := by rw [Matrix.mulVec_smul]
      _ = 0 := by rw [hd]; simp
  have hplus : ∃ j, 0 < d j := by
    have hne_neg : -d ≠ 0 := by
      intro h
      apply hne
      simpa using congrArg Neg.neg h
    have hnegneg : ∃ j, (-d) j < 0 := by
      by_contra hnot
      push_neg at hnot
      exact hne_neg (hnoray (-d) hdneg hnot)
    obtain ⟨j, hj⟩ := hnegneg
    exact ⟨j, by simpa using hj⟩
  exact ⟨hplus, hminus⟩

/-- Objective-preserving basic feasible point under the exact no-ray
hypothesis. -/
theorem exists_basic_standard_solution_objective_ge_of_no_ray {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ) (y : Fin c → ℚ)
    (hy : StandardFeasible A b y)
    (hnoray : ∀ d : Fin c → ℚ, A.mulVec d = 0 →
      (∀ j, 0 ≤ d j) → d = 0) :
    ∃ x : Fin c → ℚ,
      StandardFeasible A b x ∧
      IsBasicStandardSolution A x ∧
      standardObjective cost y ≤ standardObjective cost x := by
  exact exists_basic_standard_solution_objective_ge A b cost y hy
    (standardForm_mixed_null_of_no_nonnegative_null A hnoray)

/-- The basic point extends to a full row basis without changing its
objective value. -/
theorem exists_full_basis_objective_ge_of_no_ray {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (hnoray : ∀ d : Fin c → ℚ, A.mulVec d = 0 →
      (∀ j, 0 ≤ d j) → d = 0) :
    ∃ (S : Finset (Fin c)) (z : S → ℚ),
      S.card = r ∧
      LinearIndependent ℚ (standardRestrictedMatrix A S).col ∧
      (∀ j, 0 ≤ z j) ∧
      (standardRestrictedMatrix A S).mulVec z = b ∧
      standardObjective cost y ≤
        standardObjective cost (standardExtendZero S z) := by
  classical
  obtain ⟨x, hx, hbasic, hobj⟩ :=
    exists_basic_standard_solution_objective_ge_of_no_ray
      A b cost y hy hnoray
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

/-- Exact objective search under the no-ray premise. -/
theorem standardBasisObjectiveSearch_ge_of_no_ray {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (hnoray : ∀ d : Fin c → ℚ, A.mulVec d = 0 →
      (∀ j, 0 ≤ d j) → d = 0) :
    ∃ x : Fin c → ℚ,
      standardBasisObjectiveSearch A b cost = some x ∧
      StandardFeasible A b x ∧
      standardObjective cost y ≤ standardObjective cost x := by
  classical
  obtain ⟨S, z, hcard, hLI, hnonneg, heq, hobj⟩ :=
    exists_full_basis_objective_ge_of_no_ray
      A b cost hspan y hy hnoray
  have hcand : standardBasisCramerCandidate A b S hcard = z :=
    standardBasisCramerCandidate_eq_of_feasible A b S hcard hLI z heq
  have hacc : standardBasisAccepted A b S = true :=
    (standardBasisAccepted_iff A b S).mpr
      ⟨hcard, by simpa [hcand] using hnonneg,
        by simpa [hcand] using heq⟩
  have hlist : toColex S ∈ standardBasisCandidateList r c := by
    simp [standardBasisCandidateList_eq_selected, Finset.mem_sort, hcard]
  have hcandidate : standardBasisCandidate? A b S =
      some (standardExtendZero S z) := by
    simp [standardBasisCandidate?, hcard, hacc, hcand]
  have hmember : standardExtendZero S z ∈
      standardBasisFeasibleList A b := by
    apply List.mem_filterMap.mpr
    exact ⟨toColex S, hlist, by simpa using hcandidate⟩
  have hnonempty : standardBasisFeasibleList A b ≠ [] :=
    List.ne_nil_of_mem hmember
  cases hsearch : standardBasisObjectiveSearch A b cost with
  | none =>
      have harg :
          (standardBasisFeasibleList A b).argmax (standardObjective cost) = none :=
        hsearch
      have hempty : standardBasisFeasibleList A b = [] :=
        (List.argmax_eq_none
          (f := standardObjective cost)
          (l := standardBasisFeasibleList A b)).mp harg
      exact (hnonempty hempty).elim
  | some x =>
      have hxmem : x ∈
          (standardBasisFeasibleList A b).argmax (standardObjective cost) := by
        simpa [standardBasisObjectiveSearch] using hsearch
      have hmax : standardObjective cost (standardExtendZero S z) ≤
          standardObjective cost x :=
        List.le_of_mem_argmax hmember hxmem
      exact ⟨x, rfl, standardBasisObjectiveSearch_sound A b cost x hsearch,
        le_trans hobj hmax⟩

/-- Strict objective feasibility under the no-ray premise. -/
theorem standardBasisPositiveObjectiveSearch_complete_of_no_ray {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (cost : Fin c → ℚ)
    (hspan : Submodule.span ℚ (Set.range A.col) = ⊤)
    (y : Fin c → ℚ) (hy : StandardFeasible A b y)
    (hpositive : 0 < standardObjective cost y)
    (hnoray : ∀ d : Fin c → ℚ, A.mulVec d = 0 →
      (∀ j, 0 ≤ d j) → d = 0) :
    ∃ x : Fin c → ℚ,
      standardBasisPositiveObjectiveSearch A b cost = some x ∧
      StandardFeasible A b x ∧
      0 < standardObjective cost x := by
  obtain ⟨x, hsearch, hfeas, hge⟩ :=
    standardBasisObjectiveSearch_ge_of_no_ray
      A b cost hspan y hy hnoray
  have hxpos : 0 < standardObjective cost x := lt_of_lt_of_le hpositive hge
  refine ⟨x, ?_, hfeas, hxpos⟩
  simp [standardBasisPositiveObjectiveSearch, hsearch, hxpos]

end FairDivision.FE
