import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakInequalityBasisSearch

/-!
# Reducing a full slack basis to the original-variable block

For a matrix with a signed identity slack column for each row, the slack
columns selected by a full basis determine their coordinates directly.  The
remaining equations form a square system using only the selected original
variable columns.  Thus its determinant has size at most the number of
original-variable columns, independent of the number of inequalities.
-/

set_option autoImplicit false

namespace FairDivision.FE

variable {R V : Type*} [Fintype R] [DecidableEq R] [Fintype V] [DecidableEq V]

/-- A selected original-variable block together with selected signed slack
columns. -/
def selectedWeakSlackMatrix (B : Matrix R V ℚ) (L : Finset R) :
    Matrix R (V ⊕ L) ℚ
  | i, .inl v => B i v
  | i, .inr l => if i = l.val then -1 else 0

/-- Rows without a selected slack column. -/
def omittedWeakSlackRows (L : Finset R) : Finset R := Finset.univ \ L

/-- The small matrix left after eliminating the selected slack columns. -/
def reducedWeakSlackMatrix (B : Matrix R V ℚ) (L : Finset R) :
    Matrix (omittedWeakSlackRows L) V ℚ :=
  B.submatrix Subtype.val id

/-- A kernel vector of the reduced original-variable matrix extends to a
kernel vector of the full selected slack basis. -/
theorem reducedWeakSlack_kernel_extend
    (B : Matrix R V ℚ) (L : Finset R) (y : V → ℚ)
    (hy : (reducedWeakSlackMatrix B L).mulVec y = 0) :
    (selectedWeakSlackMatrix B L).mulVec
      (fun j => match j with
        | .inl v => y v
        | .inr l => ∑ v, B l.val v * y v) = 0 := by
  classical
  funext i
  have hsum : (selectedWeakSlackMatrix B L).mulVec
      (fun j => match j with
        | .inl v => y v
        | .inr l => ∑ v, B l.val v * y v) i =
      (∑ v, B i v * y v) -
        (if hi : i ∈ L then ∑ v, B i v * y v else 0) := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
    simp only [selectedWeakSlackMatrix]
    by_cases hi : i ∈ L
    · simp only [dif_pos hi]
      rw [Fintype.sum_eq_single (⟨i, hi⟩ : L)]
      · simp [sub_eq_add_neg]
      · intro l hne
        have hval : i ≠ l.val := by
          intro hv
          apply hne
          exact Subtype.ext hv.symm
        simp [hval]
    · simp only [dif_neg hi]
      have hne (l : L) : i ≠ l.val := by
        intro hv
        exact hi (hv ▸ l.property)
      simp [hne]
  rw [hsum]
  by_cases hi : i ∈ L
  · simp [hi]
  · have hiK : i ∈ omittedWeakSlackRows L := by
      simp [omittedWeakSlackRows, hi]
    have hzero := congrFun hy ⟨i, hiK⟩
    have hsumzero : (∑ v, B i v * y v) = 0 := by
      simpa [reducedWeakSlackMatrix, Matrix.mulVec_apply_eq_sum] using hzero
    simp [hi, hsumzero]

/-- On omitted-slack rows, the full basis equation is exactly the
reduced original-variable equation. -/
theorem reducedWeakSlack_solution
    (B : Matrix R V ℚ) (L : Finset R)
    (z : V ⊕ L → ℚ) (b : R → ℚ)
    (hz : (selectedWeakSlackMatrix B L).mulVec z = b) :
    (reducedWeakSlackMatrix B L).mulVec (fun v => z (.inl v)) =
      fun i => b i.val := by
  classical
  funext i
  have hi : i.val ∉ L := by
    simpa [omittedWeakSlackRows] using i.property
  calc
    (reducedWeakSlackMatrix B L).mulVec (fun v => z (.inl v)) i =
        ∑ v, B i.val v * z (.inl v) := rfl
    _ = (selectedWeakSlackMatrix B L).mulVec z i.val := by
      rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
      simp only [selectedWeakSlackMatrix]
      have hne (l : L) : i.val ≠ l.val := by
        intro hv
        exact hi (hv ▸ l.property)
      simp [hne]
    _ = b i.val := congrFun hz i.val

/-- Independence of a full selected slack basis forces independence of the
original-variable columns on the rows whose slack columns were omitted. -/
theorem reducedWeakSlack_mulVec_injective
    (B : Matrix R V ℚ) (L : Finset R)
    (hfull : Function.Injective (selectedWeakSlackMatrix B L).mulVec) :
    Function.Injective (reducedWeakSlackMatrix B L).mulVec := by
  have hker (y : V → ℚ)
      (hy : (reducedWeakSlackMatrix B L).mulVec y = 0) : y = 0 := by
    let z : V ⊕ L → ℚ
      | .inl v => y v
      | .inr l => ∑ v, B l.val v * y v
    have hz : (selectedWeakSlackMatrix B L).mulVec z = 0 :=
      reducedWeakSlack_kernel_extend B L y hy
    have hz0 : z = 0 := hfull (by simpa using hz)
    funext v
    exact congrFun hz0 (.inl v)
  intro y₁ y₂ h
  have hd : (reducedWeakSlackMatrix B L).mulVec (y₁ - y₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (hker (y₁ - y₂) hd)

/-- The number of omitted slack rows equals the number of selected original
variable columns in a full row-size basis. -/
theorem reducedWeakSlack_card
    (L : Finset R) (hcard : Fintype.card V + L.card = Fintype.card R) :
    Fintype.card V = (omittedWeakSlackRows L).card := by
  classical
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
  simp only [omittedWeakSlackRows] at *
  simpa using (show Fintype.card V = (Finset.univ \ L).card by
    simp only [Finset.card_univ] at hsplit
    omega)

/-- The reduced determinant is nonzero after any row reindexing matching the
selected original-variable columns to the omitted slack rows. -/
theorem reducedWeakSlack_det_ne_zero
    (B : Matrix R V ℚ) (L : Finset R)
    (e : V ≃ omittedWeakSlackRows L)
    (hfull : Function.Injective (selectedWeakSlackMatrix B L).mulVec) :
    ((reducedWeakSlackMatrix B L).submatrix e id).det ≠ 0 := by
  have hinj := reducedWeakSlack_mulVec_injective B L hfull
  have hinj' : Function.Injective
      ((reducedWeakSlackMatrix B L).submatrix e id).mulVec := by
    intro y₁ y₂ h
    apply hinj
    funext i
    have hi := congrFun h (e.symm i)
    simpa [Matrix.mulVec_apply_eq_sum] using hi
  have hLI : LinearIndependent ℚ
      ((reducedWeakSlackMatrix B L).submatrix e id).col :=
    Matrix.mulVec_injective_iff.mp hinj'
  exact Matrix.nonsingular_iff_det_ne_zero.mp
    (Matrix.Nonsingular.of_linearIndependent_col hLI)

end FairDivision.FE

namespace FairDivision.FE

/-- The signed original-variable columns in the weak-slack encoding. -/
def weakSignedVariableMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) :
    Matrix (Fin r) (Fin c ⊕ Fin c) ℚ
  | i, .inl j => A i j
  | i, .inr j => -A i j

/-- Restrict the signed original-variable columns to a selected set. -/
def weakSelectedVariableMatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (V : Finset (Fin c ⊕ Fin c)) : Matrix (Fin r) V ℚ :=
  (weakSignedVariableMatrix A).submatrix id Subtype.val

/-- The explicit selected weak-slack block is the corresponding submatrix
of the original weak-slack encoding. -/
theorem selectedWeakSlackMatrix_eq_submatrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (V : Finset (Fin c ⊕ Fin c)) (L : Finset (Fin r)) :
    selectedWeakSlackMatrix (weakSelectedVariableMatrix A V) L =
      (weakSlackMatrix A).submatrix id
        (fun j : V ⊕ L =>
          match j with
          | .inl v => .inl v.val
          | .inr l => .inr l.val) := by
  ext i j
  cases j with
  | inl v =>
      cases hv : v.val with
      | inl j => simp [selectedWeakSlackMatrix, weakSelectedVariableMatrix,
          weakSignedVariableMatrix, weakSlackMatrix, hv]
      | inr j => simp [selectedWeakSlackMatrix, weakSelectedVariableMatrix,
          weakSignedVariableMatrix, weakSlackMatrix, hv]
  | inr l => rfl

/-- A full selected weak-slack basis has a nonsingular reduced original-
variable matrix. Its size is at most twice the number of unrestricted
variables, regardless of the number of inequality rows. -/
theorem weakSlack_selected_reduced_det_ne_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (V : Finset (Fin c ⊕ Fin c)) (L : Finset (Fin r))
    (e : V ≃ omittedWeakSlackRows L)
    (hfull : LinearIndependent ℚ
      ((weakSlackMatrix A).submatrix id
        (fun j : V ⊕ L =>
          match j with
          | .inl v => .inl v.val
          | .inr l => .inr l.val)).col) :
    ((reducedWeakSlackMatrix (weakSelectedVariableMatrix A V) L).submatrix e id).det ≠ 0 := by
  classical
  have hmatrix := selectedWeakSlackMatrix_eq_submatrix A V L
  have hinj : Function.Injective
      (selectedWeakSlackMatrix (weakSelectedVariableMatrix A V) L).mulVec :=
    Matrix.mulVec_injective_iff.mpr (hmatrix.symm ▸ hfull)
  exact reducedWeakSlack_det_ne_zero (weakSelectedVariableMatrix A V) L e hinj

/-- The selected original-variable block has at most two copies of each
unrestricted variable. -/
theorem weakSelectedVariableMatrix_card_le {c : ℕ}
    (V : Finset (Fin c ⊕ Fin c)) : V.card ≤ c + c := by
  simpa using Finset.card_le_card (Finset.subset_univ V)

end FairDivision.FE

namespace FairDivision.FE

/-- Original-variable columns of a Fin-indexed selected weak-slack basis. -/
def weakBasisVariableColumns {r c : ℕ}
    (S : Finset (Fin (c + c + r))) : Finset (Fin c ⊕ Fin c) :=
  Finset.univ.filter (fun v => (weakSlackFinEquiv r c).symm (.inl v) ∈ S)

/-- Slack rows whose columns belong to a Fin-indexed selected basis. -/
def weakBasisSlackRows {r c : ℕ}
    (S : Finset (Fin (c + c + r))) : Finset (Fin r) :=
  Finset.univ.filter (fun i => (weakSlackFinEquiv r c).symm (.inr i) ∈ S)

/-- A selected weak-slack basis splits canonically into its original-variable
and slack columns. -/
def weakBasisSplitEquiv {r c : ℕ}
    (S : Finset (Fin (c + c + r))) :
    S ≃ weakBasisVariableColumns S ⊕ weakBasisSlackRows S := by
  let e := weakSlackFinEquiv r c
  let q : ((Fin c ⊕ Fin c) ⊕ Fin r) → Prop := fun x => e.symm x ∈ S
  let eS : S ≃ {x // q x} :=
    e.subtypeEquiv (by intro j; simp [q, e])
  let eV : {v : Fin c ⊕ Fin c // q (.inl v)} ≃ weakBasisVariableColumns S :=
    Equiv.subtypeEquivRight (by intro v; simp [q, weakBasisVariableColumns, e])
  let eL : {i : Fin r // q (.inr i)} ≃ weakBasisSlackRows S :=
    Equiv.subtypeEquivRight (by intro i; simp [q, weakBasisSlackRows, e])
  exact (eS.trans Equiv.subtypeSum).trans (Equiv.sumCongr eV eL)

/-- The exact cardinality decomposition of a selected weak-slack basis. -/
theorem weakBasisSplit_card {r c : ℕ}
    (S : Finset (Fin (c + c + r))) :
    S.card = (weakBasisVariableColumns S).card +
      (weakBasisSlackRows S).card := by
  classical
  have h := Fintype.card_congr (weakBasisSplitEquiv S)
  simpa using h

end FairDivision.FE

namespace FairDivision.FE

private theorem weakBasisSplitEquiv_symm_inl {r c : ℕ}
    (S : Finset (Fin (c + c + r)))
    (v : weakBasisVariableColumns S) :
    ((weakBasisSplitEquiv S).symm (.inl v)).val =
      (weakSlackFinEquiv r c).symm (.inl v.val) := by
  rfl

private theorem weakBasisSplitEquiv_symm_inr {r c : ℕ}
    (S : Finset (Fin (c + c + r)))
    (l : weakBasisSlackRows S) :
    ((weakBasisSplitEquiv S).symm (.inr l)).val =
      (weakSlackFinEquiv r c).symm (.inr l.val) := by
  rfl

/-- Reindexing a full Fin-indexed weak-slack basis by its canonical split
produces the selected variable-plus-slack matrix. -/
theorem weakBasisSplit_matrix {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + c + r))) :
    (standardRestrictedMatrix (weakSlackFinMatrix A) S).submatrix id
      (weakBasisSplitEquiv S).symm =
    selectedWeakSlackMatrix
      (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
      (weakBasisSlackRows S) := by
  ext i j
  cases j with
  | inl v =>
      cases hv : v.val with
      | inl j =>
          simp [standardRestrictedMatrix, weakSlackFinMatrix,
            weakBasisSplitEquiv_symm_inl, selectedWeakSlackMatrix,
            weakSelectedVariableMatrix, weakSignedVariableMatrix,
            weakSlackMatrix, hv]
      | inr j =>
          simp [standardRestrictedMatrix, weakSlackFinMatrix,
            weakBasisSplitEquiv_symm_inl, selectedWeakSlackMatrix,
            weakSelectedVariableMatrix, weakSignedVariableMatrix,
            weakSlackMatrix, hv]
  | inr l =>
      simp [standardRestrictedMatrix, weakSlackFinMatrix,
        weakBasisSplitEquiv_symm_inr, selectedWeakSlackMatrix,
        weakSlackMatrix]

/-- A full independent basis of the Fin-indexed weak-slack matrix leaves a
nonsingular reduced matrix on the omitted slack rows. -/
theorem weakSlackFinBasis_reduced_det_ne_zero {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + c + r)))
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (weakSlackFinMatrix A) S).col)
    (e : weakBasisVariableColumns S ≃
      omittedWeakSlackRows (weakBasisSlackRows S)) :
    ((reducedWeakSlackMatrix
      (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
      (weakBasisSlackRows S)).submatrix e id).det ≠ 0 := by
  have hfull : Function.Injective
      (selectedWeakSlackMatrix
        (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
        (weakBasisSlackRows S)).mulVec := by
    rw [← weakBasisSplit_matrix A S]
    intro x y hxy
    have hxy' :
        (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec
          (x ∘ weakBasisSplitEquiv S) =
        (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec
          (y ∘ weakBasisSplitEquiv S) := by
      simpa [Matrix.submatrix_mulVec_equiv, Function.comp_def] using hxy
    have heq := (Matrix.mulVec_injective_iff.mpr hLI) hxy'
    funext j
    have hj := congrFun heq ((weakBasisSplitEquiv S).symm j)
    simpa using hj
  exact reducedWeakSlack_det_ne_zero
    (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
    (weakBasisSlackRows S) e hfull

end FairDivision.FE

namespace FairDivision.FE

/-- A full row-size basis has equally many selected original-variable
columns and omitted slack rows. -/
theorem weakSlackFinBasis_reduced_card {r c : ℕ}
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    (weakBasisVariableColumns S).card =
      (omittedWeakSlackRows (weakBasisSlackRows S)).card := by
  classical
  have hsplit := weakBasisSplit_card S
  have hrows : Fintype.card (weakBasisVariableColumns S) +
      (weakBasisSlackRows S).card = Fintype.card (Fin r) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (show (weakBasisVariableColumns S).card +
        (weakBasisSlackRows S).card = r by omega)
  simpa only [Fintype.card_coe] using
    (reducedWeakSlack_card (V := weakBasisVariableColumns S)
      (L := weakBasisSlackRows S) hrows)

/-- Canonical finite equivalence used to state the small Cramer system. -/
noncomputable def weakSlackFinBasisReducedEquiv {r c : ℕ}
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    weakBasisVariableColumns S ≃
      omittedWeakSlackRows (weakBasisSlackRows S) :=
  Finset.equivOfCardEq (weakSlackFinBasis_reduced_card S hcard)

/-- The reduced Cramer determinant from an arbitrary full independent basis
of the actual Fin-indexed weak-slack matrix. -/
theorem weakSlackFinBasis_reduced_cramer {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + c + r)))
    (hcard : S.card = r)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (weakSlackFinMatrix A) S).col) :
    ((reducedWeakSlackMatrix
      (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
      (weakBasisSlackRows S)).submatrix
        (weakSlackFinBasisReducedEquiv S hcard) id).det ≠ 0 :=
  weakSlackFinBasis_reduced_det_ne_zero A S hLI
    (weakSlackFinBasisReducedEquiv S hcard)

end FairDivision.FE

namespace FairDivision.FE

/-- The basis coefficients on selected original-variable columns solve the
small system on omitted-slack rows. This is the equation to which reduced
Cramer bounds can be applied. -/
theorem weakSlackFinBasis_reduced_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + c + r)))
    (z : S → ℚ) (b : Fin r → ℚ)
    (hz : (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec z = b) :
    (reducedWeakSlackMatrix
      (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
      (weakBasisSlackRows S)).mulVec
        (fun v => z ((weakBasisSplitEquiv S).symm (.inl v))) =
      fun i => b i.val := by
  let w : weakBasisVariableColumns S ⊕ weakBasisSlackRows S → ℚ :=
    z ∘ (weakBasisSplitEquiv S).symm
  have hw : (selectedWeakSlackMatrix
      (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
      (weakBasisSlackRows S)).mulVec w = b := by
    rw [← weakBasisSplit_matrix A S]
    simpa [w, Matrix.submatrix_mulVec_equiv, Function.comp_def] using hz
  exact reducedWeakSlack_solution
    (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
    (weakBasisSlackRows S) w b hw

end FairDivision.FE
