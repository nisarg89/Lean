import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormBasisSearchCorrect

/-!
# Exact basis search for rational weak linear inequalities

An unrestricted variable is split into its positive and negative parts.
One nonnegative slack variable per row then turns `b ≤ A x` into standard
form. The slack block spans the row space, so the full-basis scan is both
sound and complete. This exact scanner is not yet a polynomial-time LP
routine: its current Cramer implementation computes row-size determinants.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A rational weak-inequality system in the convention used by the FE
comparison and divisible-program rows. -/
def WeakFeasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) : Prop :=
  ∀ i, b i ≤ ∑ j, A i j * x j

/-- Standard-form matrix with positive/negative variable copies and one
negative identity slack block. -/
def weakSlackMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r) ((Fin c ⊕ Fin c) ⊕ Fin r) ℚ
  | i, .inl (.inl j) => A i j
  | i, .inl (.inr j) => -A i j
  | i, .inr k => if i = k then -1 else 0

/-- Recover the unrestricted vector from a standard-form solution. -/
def weakSlackDecode {r c : ℕ}
    (z : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ) : Fin c → ℚ :=
  fun j => z (.inl (.inl j)) - z (.inl (.inr j))

/-- Constructive order of the two variable copies followed by the row
slacks. -/
def weakSlackFinEquiv (r c : ℕ) :
    Fin (c + c + r) ≃ ((Fin c ⊕ Fin c) ⊕ Fin r) :=
  (finSumFinEquiv.symm : Fin (c + c + r) ≃ Fin (c + c) ⊕ Fin r).trans
    (Equiv.sumCongr
      (finSumFinEquiv.symm : Fin (c + c) ≃ Fin c ⊕ Fin c)
      (Equiv.refl (Fin r)))

/-- Fin-indexed form required by the finite basis scanner. -/
def weakSlackFinMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r) (Fin (c + c + r)) ℚ :=
  (weakSlackMatrix A).submatrix id (weakSlackFinEquiv r c)

/-- The exact Boolean basis scan for weak rational inequalities. -/
def weakFeasibilitySearch {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) : Bool :=
  standardBasisFeasibilitySearch (weakSlackFinMatrix A) b

/-- The row equations and nonnegativity before reindexing the columns. -/
def WeakSlackFeasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (z : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ (weakSlackMatrix A).mulVec z = b

/-- The row equation after splitting unrestricted variables and adding
slack. -/
theorem weakSlackMatrix_mulVec {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (z : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ) (i : Fin r) :
    (weakSlackMatrix A).mulVec z i =
      (∑ j, A i j * weakSlackDecode z j) - z (.inr i) := by
  classical
  simp [weakSlackMatrix, weakSlackDecode, Matrix.mulVec_apply_eq_sum,
    Fintype.sum_sum_type, Finset.sum_add_distrib, mul_add,
    Finset.sum_neg_distrib, eq_comm, sub_eq_add_neg]

/-- The signed slack columns alone span the row space. -/
theorem weakSlackMatrix_span {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Submodule.span ℚ (Set.range (weakSlackMatrix A).col) = ⊤ := by
  classical
  apply top_unique
  intro v _
  rw [← Matrix.range_mulVecLin]
  let z : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ
    | .inl _ => 0
    | .inr i => -v i
  refine ⟨z, ?_⟩
  funext i
  simp [z, weakSlackMatrix, Matrix.mulVec_apply_eq_sum,
    Fintype.sum_sum_type, eq_comm]

/-- Reindexing to `Fin` preserves the spanning slack columns. -/
theorem weakSlackFinMatrix_span {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Submodule.span ℚ (Set.range (weakSlackFinMatrix A).col) = ⊤ := by
  have hrange : Set.range (weakSlackFinMatrix A).col =
      Set.range (weakSlackMatrix A).col := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨weakSlackFinEquiv r c j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨(weakSlackFinEquiv r c).symm j, ?_⟩
      funext i
      change (weakSlackMatrix A) i
        ((weakSlackFinEquiv r c) ((weakSlackFinEquiv r c).symm j)) =
        (weakSlackMatrix A) i j
      simp
  rw [hrange]
  exact weakSlackMatrix_span A

/-- Standard feasibility is unchanged by the constructive column
reindexing. -/
theorem weakSlackFin_feasible_iff {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (z : Fin (c + c + r) → ℚ) :
    StandardFeasible (weakSlackFinMatrix A) b z ↔
      WeakSlackFeasible A b (z ∘ (weakSlackFinEquiv r c).symm) := by
  constructor
  · rintro ⟨hnonneg, heq⟩
    refine ⟨?_, ?_⟩
    · intro j
      exact hnonneg ((weakSlackFinEquiv r c).symm j)
    · simpa [weakSlackFinMatrix, Matrix.submatrix_mulVec_equiv]
        using heq
  · rintro ⟨hnonneg, heq⟩
    refine ⟨?_, ?_⟩
    · intro j
      simpa using hnonneg (weakSlackFinEquiv r c j)
    · simpa [weakSlackFinMatrix, Matrix.submatrix_mulVec_equiv]
        using heq

/-- A standard-form solution decodes to a feasible weak-inequality point. -/
theorem weakSlackDecode_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (z : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ)
    (hz : WeakSlackFeasible A b z) :
    WeakFeasible A b (weakSlackDecode z) := by
  intro i
  have hi := congrFun hz.2 i
  have hs := hz.1 (.inr i)
  rw [weakSlackMatrix_mulVec] at hi
  linarith

/-- Encode a feasible unrestricted point with nonnegative variable copies
and the exact row slacks. -/
def weakSlackEncode {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) : ((Fin c ⊕ Fin c) ⊕ Fin r) → ℚ
  | .inl (.inl j) => (x j)⁺
  | .inl (.inr j) => (x j)⁻
  | .inr i => (∑ j, A i j * x j) - b i

/-- Every feasible weak-inequality point has a standard-form encoding. -/
theorem weakSlackEncode_feasible {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (x : Fin c → ℚ) (hx : WeakFeasible A b x) :
    WeakSlackFeasible A b (weakSlackEncode A b x) := by
  constructor
  · intro j
    rcases j with ((j | j) | i)
    · exact posPart_nonneg _
    · exact negPart_nonneg _
    · exact sub_nonneg.mpr (hx i)
  · funext i
    rw [weakSlackMatrix_mulVec]
    simp [weakSlackDecode, weakSlackEncode, posPart_sub_negPart]

/-- Exact correctness of the finite Boolean basis scan for weak rational
linear systems. -/
theorem weakFeasibilitySearch_correct {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ) :
    weakFeasibilitySearch A b = true ↔
      ∃ x : Fin c → ℚ, WeakFeasible A b x := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := standardBasisFeasibilitySearch_sound
      (weakSlackFinMatrix A) b h
    let u := z ∘ (weakSlackFinEquiv r c).symm
    exact ⟨weakSlackDecode u,
      weakSlackDecode_feasible A b u
        ((weakSlackFin_feasible_iff A b z).mp hz)⟩
  · rintro ⟨x, hx⟩
    let z := (weakSlackEncode A b x) ∘ weakSlackFinEquiv r c
    have hz : StandardFeasible (weakSlackFinMatrix A) b z :=
      (weakSlackFin_feasible_iff A b z).mpr (by
        simpa [z, Function.comp_def] using weakSlackEncode_feasible A b x hx)
    exact standardBasisFeasibilitySearch_complete
      (weakSlackFinMatrix A) b (weakSlackFinMatrix_span A) z hz

end FairDivision.FE
