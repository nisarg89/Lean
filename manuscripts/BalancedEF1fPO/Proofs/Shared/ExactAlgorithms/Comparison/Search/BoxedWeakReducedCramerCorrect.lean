import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.BoxedWeakReducedBasisBridge

/-!
# Correctness of boxed small-order Cramer reconstruction

For an independent full boxed basis, row negation preserves its solution.
The selected shifted-variable coordinates solve the reduced square system;
the selected diagonal slacks are their row residuals. Hence the executable
small-order candidate equals the full-basis solution exactly.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- The selected boxed basis equation after negating upper-bound rows. -/
theorem boxedSelectedSigned_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c))))
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec z =
      boxedWeakFinRhs A b lo hi) :
    (selectedWeakSlackMatrix
      (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
      (boxedBasisSlackRows S)).mulVec
        (z ∘ (boxedBasisSplitEquiv S).symm) =
      boxedNegativeSlackRhs A b lo hi := by
  let w : boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S → ℚ :=
    z ∘ (boxedBasisSplitEquiv S).symm
  have hsource (row : Fin r ⊕ Fin c) :
      (boxedSelectedSourceMatrix A S).mulVec w row =
        boxedWeakSlackRhs A b lo hi row := by
    have h := congrFun hz ((boxedWeakRowFinEquiv r c).symm row)
    simpa [boxedSelectedSourceMatrix, boxedWeakFinRhs, w,
      Matrix.submatrix_mulVec_equiv, Function.comp_def] using h
  funext row
  have h := hsource row
  rw [boxedSelectedSourceMatrix_mulVec A S w row] at h
  cases row with
  | inl i =>
      simpa [w, boxedRowMultiplier, boxedNegativeSlackRhs,
        boxedWeakSlackRhs] using h
  | inr j =>
      dsimp [w, boxedRowMultiplier, boxedNegativeSlackRhs,
        boxedWeakSlackRhs] at h ⊢
      linarith

/-- The reduced Cramer solve returns the shifted-variable coordinates of
any independent full boxed-basis solution. -/
theorem boxedReducedVariableCandidate_eq_of_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (boxedWeakFinMatrix A) S).col)
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec z =
      boxedWeakFinRhs A b lo hi) :
    boxedReducedVariableCandidate A b lo hi S hcard =
      fun v => z ((boxedBasisSplitEquiv S).symm (.inl v)) := by
  let e := boxedBasisReducedOrderEquiv S hcard
  let B := boxedReducedSquare A S hcard
  let y : boxedBasisVariableColumns S → ℚ :=
    fun v => z ((boxedBasisSplitEquiv S).symm (.inl v))
  have hdet : B.det ≠ 0 := boxedReducedSquare_det_ne_zero A S hcard hLI
  have hred := reducedWeakSlack_solution
    (boxedSelectedVariableMatrix A (boxedBasisVariableColumns S))
    (boxedBasisSlackRows S)
    (z ∘ (boxedBasisSplitEquiv S).symm)
    (boxedNegativeSlackRhs A b lo hi)
    (boxedSelectedSigned_solution A b lo hi S z hz)
  have hBy : B.mulVec y =
      fun v => boxedNegativeSlackRhs A b lo hi (e v).val := by
    funext v
    have hv := congrFun hred (e v)
    simpa [B, boxedReducedSquare, y, e,
      Matrix.mulVec_apply_eq_sum] using hv
  exact finiteRationalCramerCandidate_eq_of_mulVec
    B (fun v => boxedNegativeSlackRhs A b lo hi (e v).val)
    y hdet hBy

/-- The full small-order candidate reconstructs any independent selected
boxed basis solution exactly. -/
theorem boxedReducedBasisCandidate_eq_of_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (lo hi : Fin c → ℚ)
    (S : Finset (Fin (c + (r + c)))) (hcard : S.card = r + c)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (boxedWeakFinMatrix A) S).col)
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix (boxedWeakFinMatrix A) S).mulVec z =
      boxedWeakFinRhs A b lo hi) :
    boxedReducedBasisCandidate A b lo hi S hcard = z := by
  let e := boxedBasisSplitEquiv S
  let B := boxedSelectedVariableMatrix A (boxedBasisVariableColumns S)
  let w : boxedBasisVariableColumns S ⊕ boxedBasisSlackRows S → ℚ :=
    z ∘ e.symm
  have hw : (selectedWeakSlackMatrix B (boxedBasisSlackRows S)).mulVec w =
      boxedNegativeSlackRhs A b lo hi := by
    exact boxedSelectedSigned_solution A b lo hi S z hz
  have hy := boxedReducedVariableCandidate_eq_of_solution
    A b lo hi S hcard hLI z hz
  have hyv (v : boxedBasisVariableColumns S) :
      boxedReducedVariableCandidate A b lo hi S hcard v = w (.inl v) := by
    exact congrFun hy v
  funext j
  cases hj : e j with
  | inl v =>
      have hje : e.symm (.inl v) = j := by
        simpa [hj] using e.symm_apply_apply j
      calc
        boxedReducedBasisCandidate A b lo hi S hcard j =
            boxedReducedVariableCandidate A b lo hi S hcard v := by
          simp [boxedReducedBasisCandidate, e, hj]
        _ = w (.inl v) := hyv v
        _ = z j := by simp [w, e, hje]
  | inr l =>
      have hl := selectedWeakSlack_slack_eq_of_solution
        B (boxedBasisSlackRows S) w
        (boxedNegativeSlackRhs A b lo hi) hw l
      have hje : e.symm (.inr l) = j := by
        simpa [hj] using e.symm_apply_apply j
      calc
        boxedReducedBasisCandidate A b lo hi S hcard j =
            (∑ v, B l.val v *
              boxedReducedVariableCandidate A b lo hi S hcard v) -
                boxedNegativeSlackRhs A b lo hi l.val := by
          simp [boxedReducedBasisCandidate, e, hj, B]
        _ = (∑ v, B l.val v * w (.inl v)) -
              boxedNegativeSlackRhs A b lo hi l.val := by
          simp_rw [hyv]
        _ = w (.inr l) := hl.symm
        _ = z j := by simp [w, e, hje]

end FairDivision.FE
