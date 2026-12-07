import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedWeakStandardForm

/-!
# Exact margin search for bounded rational weak systems

This module numbers the shifted standard-form rows and columns, then runs
the exact objective scan. The caller chooses one original variable as a
nonnegative margin, with lower bound zero; the objective selects precisely
that shifted coordinate. The result is an exact, potentially exponential,
positive-margin feasibility oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Constructive numbering of original weak rows and upper-bound rows. -/
def boxedWeakRowFinEquiv (r c : ℕ) :
    Fin (r + c) ≃ Fin r ⊕ Fin c :=
  finSumFinEquiv.symm

/-- Constructive numbering of shifted variables and both slack blocks. -/
def boxedWeakColumnFinEquiv (r c : ℕ) :
    Fin (c + (r + c)) ≃ Fin c ⊕ (Fin r ⊕ Fin c) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin c)) finSumFinEquiv.symm)

/-- Fin-indexed boxed standard-form matrix. -/
def boxedWeakFinMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin (r + c)) (Fin (c + (r + c))) ℚ :=
  (boxedWeakSlackMatrix A).submatrix
    (boxedWeakRowFinEquiv r c) (boxedWeakColumnFinEquiv r c)

/-- Fin-indexed boxed standard-form right-hand side. -/
def boxedWeakFinRhs {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) : Fin (r + c) → ℚ :=
  (boxedWeakSlackRhs A b lo hi) ∘ boxedWeakRowFinEquiv r c

/-- The shifted objective coefficient of one selected original variable. -/
def boxedWeakMarginCost {r c : ℕ} (margin : Fin c) :
    Fin (c + (r + c)) → ℚ :=
  fun j => if boxedWeakColumnFinEquiv r c j = Sum.inl margin then 1 else 0

/-- Exact search for a boxed weak-system solution with positive selected
margin, under the caller's zero lower bound for that margin. -/
def boxedWeakPositiveMarginSearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) :
    Option (Fin c → ℚ) :=
  (standardBasisPositiveObjectiveSearch
    (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi)
    (boxedWeakMarginCost margin)).map fun z =>
      boxedWeakSlackDecode lo
        (z ∘ (boxedWeakColumnFinEquiv r c).symm)

/-- Matrix reindexing preserves the boxed standard-form equations. -/
theorem boxedWeakFin_feasible_iff {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (z : Fin (c + (r + c)) → ℚ) :
    StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) z ↔
      (∀ j, 0 ≤ (z ∘ (boxedWeakColumnFinEquiv r c).symm) j) ∧
      (boxedWeakSlackMatrix A).mulVec
        (z ∘ (boxedWeakColumnFinEquiv r c).symm) =
          boxedWeakSlackRhs A b lo hi := by
  constructor
  · rintro ⟨hnonneg, heq⟩
    refine ⟨?_, ?_⟩
    · intro j
      exact hnonneg ((boxedWeakColumnFinEquiv r c).symm j)
    · funext row
      have h := congrFun heq ((boxedWeakRowFinEquiv r c).symm row)
      simpa [boxedWeakFinMatrix, boxedWeakFinRhs,
        Matrix.submatrix_mulVec_equiv] using h
  · rintro ⟨hnonneg, heq⟩
    refine ⟨?_, ?_⟩
    · intro j
      simpa using hnonneg (boxedWeakColumnFinEquiv r c j)
    · funext row
      have h := congrFun heq (boxedWeakRowFinEquiv r c row)
      simpa [boxedWeakFinMatrix, boxedWeakFinRhs,
        Matrix.submatrix_mulVec_equiv] using h

/-- Every nonnegative null direction of the Fin-indexed matrix vanishes. -/
theorem boxedWeakFin_no_nonnegative_null {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (d : Fin (c + (r + c)) → ℚ)
    (hd : (boxedWeakFinMatrix A).mulVec d = 0)
    (hdnonneg : ∀ j, 0 ≤ d j) : d = 0 := by
  let e := boxedWeakColumnFinEquiv r c
  have heq : (boxedWeakSlackMatrix A).mulVec (d ∘ e.symm) = 0 := by
    funext row
    have h := congrFun hd ((boxedWeakRowFinEquiv r c).symm row)
    simpa [boxedWeakFinMatrix, e,
      Matrix.submatrix_mulVec_equiv] using h
  have hnonneg : ∀ j, 0 ≤ (d ∘ e.symm) j :=
    fun j => hdnonneg (e.symm j)
  have hzero := boxedWeakSlackMatrix_no_nonnegative_null A
    (d ∘ e.symm) heq hnonneg
  funext j
  have h := congrFun hzero (e j)
  simpa [e] using h

/-- The Fin-indexed shifted standard-form columns span the row space. -/
theorem boxedWeakFin_span {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Submodule.span ℚ (Set.range (boxedWeakFinMatrix A).col) = ⊤ := by
  classical
  apply top_unique
  intro v _
  rw [← Matrix.range_mulVecLin]
  let original : (Fin r ⊕ Fin c) → ℚ :=
    v ∘ (boxedWeakRowFinEquiv r c).symm
  have hspan := boxedWeakSlackMatrix_span A
  have horiginal : original ∈
      Submodule.span ℚ (Set.range (boxedWeakSlackMatrix A).col) := by
    rw [hspan]
    trivial
  rw [← Matrix.range_mulVecLin] at horiginal
  obtain ⟨z, hz⟩ := horiginal
  refine ⟨z ∘ boxedWeakColumnFinEquiv r c, ?_⟩
  funext row
  have h := congrFun hz (boxedWeakRowFinEquiv r c row)
  simpa [boxedWeakFinMatrix, original,
    Matrix.submatrix_mulVec_equiv, Function.comp_def] using h

/-- The shifted objective equals the selected shifted coordinate. -/
theorem boxedWeakMarginCost_objective {r c : ℕ}
    (margin : Fin c) (z : Fin (c + (r + c)) → ℚ) :
    standardObjective (boxedWeakMarginCost margin) z =
      z ((boxedWeakColumnFinEquiv r c).symm (.inl margin)) := by
  classical
  let e := boxedWeakColumnFinEquiv r c
  have hkey (j : Fin (c + (r + c))) :
      (e j = Sum.inl margin) ↔
        j = e.symm (Sum.inl margin) := by
    constructor
    · intro hj
      apply e.injective
      simpa using hj
    · intro hj
      simp [hj]
  change (∑ j, (if e j = Sum.inl margin then (1 : ℚ) else 0) * z j) =
    z (e.symm (Sum.inl margin))
  simp_rw [hkey]
  simp

/-- A returned point satisfies every weak row and box bound, and has
strictly positive selected original coordinate when its lower bound is zero. -/
theorem boxedWeakPositiveMarginSearch_sound {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) (hlo : lo margin = 0)
    (x : Fin c → ℚ)
    (hx : boxedWeakPositiveMarginSearch A b lo hi margin = some x) :
    BoxedWeakFeasible A b lo hi x ∧ 0 < x margin := by
  unfold boxedWeakPositiveMarginSearch at hx
  cases hsearch : standardBasisPositiveObjectiveSearch
    (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi)
    (boxedWeakMarginCost margin) with
  | none => simp [hsearch] at hx
  | some z =>
      have hzx : boxedWeakSlackDecode lo
          (z ∘ (boxedWeakColumnFinEquiv r c).symm) = x := by
        simpa [hsearch] using hx
      subst x
      obtain ⟨hfeas, hpositive⟩ :=
        standardBasisPositiveObjectiveSearch_sound
          (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi)
          (boxedWeakMarginCost margin) z hsearch
      have hboxed := (boxedWeakFin_feasible_iff A b lo hi z).mp hfeas
      refine ⟨boxedWeakSlackDecode_feasible A b lo hi _ hboxed, ?_⟩
      rw [boxedWeakMarginCost_objective] at hpositive
      simpa [boxedWeakSlackDecode, hlo] using hpositive

/-- A boxed feasible point with positive selected coordinate is found by
the exact margin scan. -/
theorem boxedWeakPositiveMarginSearch_complete {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ) (margin : Fin c) (hlo : lo margin = 0)
    (x : Fin c → ℚ)
    (hx : BoxedWeakFeasible A b lo hi x)
    (hpositive : 0 < x margin) :
    ∃ y : Fin c → ℚ,
      boxedWeakPositiveMarginSearch A b lo hi margin = some y ∧
      BoxedWeakFeasible A b lo hi y ∧ 0 < y margin := by
  let z₀ := boxedWeakSlackEncode A b lo hi x
  let z : Fin (c + (r + c)) → ℚ :=
    z₀ ∘ boxedWeakColumnFinEquiv r c
  have hz₀ := boxedWeakSlackEncode_feasible A b lo hi x hx
  have hz : StandardFeasible (boxedWeakFinMatrix A)
      (boxedWeakFinRhs A b lo hi) z :=
    (boxedWeakFin_feasible_iff A b lo hi z).mpr (by
      simpa [z, z₀, Function.comp_def] using hz₀)
  have hzpositive : 0 < standardObjective (boxedWeakMarginCost margin) z := by
    rw [boxedWeakMarginCost_objective]
    simpa [z, z₀, boxedWeakSlackEncode, hlo] using hpositive
  obtain ⟨w, hsearch, _, _⟩ :=
    standardBasisPositiveObjectiveSearch_complete_of_no_ray
      (boxedWeakFinMatrix A) (boxedWeakFinRhs A b lo hi)
      (boxedWeakMarginCost margin) (boxedWeakFin_span A)
      z hz hzpositive (boxedWeakFin_no_nonnegative_null A)
  let y := boxedWeakSlackDecode lo
    (w ∘ (boxedWeakColumnFinEquiv r c).symm)
  have hysearch : boxedWeakPositiveMarginSearch A b lo hi margin = some y := by
    simp [boxedWeakPositiveMarginSearch, hsearch, y]
  obtain ⟨hy, hypos⟩ :=
    boxedWeakPositiveMarginSearch_sound A b lo hi margin hlo y hysearch
  exact ⟨y, hysearch, hy, hypos⟩

end FairDivision.FE
