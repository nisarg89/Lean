import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Basis.WeakSlackReducedBasis
import Mathlib.Data.Finset.Sort

/-!
# Executable Cramer candidate on the reduced weak-slack basis

A selected full basis of a rational weak system contains one signed identity
slack column per selected row. Only the omitted slack rows require a Cramer
solve. The square determinant therefore has order at most twice the number of
unrestricted original variables, independent of the number of weak rows.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Cramer's rule on an arbitrary finite ordered rational index type. -/
def finiteRationalCramerCandidate {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (b : I → ℚ) : I → ℚ :=
  fun i => B.cramer b i / B.det

/-- The finite-index Cramer candidate recovers any solution of a nonsingular
square system. -/
theorem finiteRationalCramerCandidate_eq_of_mulVec
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℚ) (b z : I → ℚ)
    (hdet : B.det ≠ 0) (hz : B.mulVec z = b) :
    finiteRationalCramerCandidate B b = z := by
  have hcramer : B.cramer b = B.det • z := by
    rw [← hz, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  simp only [finiteRationalCramerCandidate, hcramer,
    Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_left₀ (z i) hdet

/-- Increasing orders on the selected variable columns and omitted rows
give a computable matching of their equally sized finite index types. -/
def weakSlackFinBasisReducedOrderEquiv {r c : ℕ}
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    weakBasisVariableColumns S ≃
      omittedWeakSlackRows (weakBasisSlackRows S) := by
  letI : LinearOrder (Fin c ⊕ Fin c) :=
    LinearOrder.lift' (finSumFinEquiv : Fin c ⊕ Fin c ≃ Fin (c + c))
      (finSumFinEquiv : Fin c ⊕ Fin c ≃ Fin (c + c)).injective
  exact ((weakBasisVariableColumns S).orderIsoOfFin rfl).toEquiv.symm.trans
    ((omittedWeakSlackRows (weakBasisSlackRows S)).orderIsoOfFin
      (weakSlackFinBasis_reduced_card S hcard).symm).toEquiv

/-- The reduced square system using the increasing-order row matching. -/
def weakSlackReducedSquare {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    Matrix (weakBasisVariableColumns S) (weakBasisVariableColumns S) ℚ :=
  (reducedWeakSlackMatrix
    (weakSelectedVariableMatrix A (weakBasisVariableColumns S))
    (weakBasisSlackRows S)).submatrix
      (weakSlackFinBasisReducedOrderEquiv S hcard) id

/-- Compute only the selected original-variable coordinates by reduced
Cramer's rule. -/
def weakSlackReducedVariableCandidate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) :
    weakBasisVariableColumns S → ℚ :=
  finiteRationalCramerCandidate (weakSlackReducedSquare A S hcard)
    (fun v => b ((weakSlackFinBasisReducedOrderEquiv S hcard) v).val)

/-- On an independent full basis, the reduced Cramer candidate equals the
original-variable coordinates of any full-basis solution. -/
theorem weakSlackReducedVariableCandidate_eq_of_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (weakSlackFinMatrix A) S).col)
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec z = b) :
    weakSlackReducedVariableCandidate A b S hcard =
      fun v => z ((weakBasisSplitEquiv S).symm (.inl v)) := by
  let e := weakSlackFinBasisReducedOrderEquiv S hcard
  let B := weakSlackReducedSquare A S hcard
  let y : weakBasisVariableColumns S → ℚ :=
    fun v => z ((weakBasisSplitEquiv S).symm (.inl v))
  have hdet : B.det ≠ 0 :=
    weakSlackFinBasis_reduced_det_ne_zero A S hLI e
  have hred := weakSlackFinBasis_reduced_solution A S z b hz
  have hBy : B.mulVec y = (fun v => b (e v).val) := by
    funext v
    have hv := congrFun hred (e v)
    simpa [B, weakSlackReducedSquare, y, e, Matrix.mulVec_apply_eq_sum] using hv
  exact finiteRationalCramerCandidate_eq_of_mulVec B (fun v => b (e v).val) y hdet hBy

end FairDivision.FE

namespace FairDivision.FE

/-- A selected signed-identity slack coordinate is the corresponding row
residual after the original-variable coordinates are known. -/
theorem selectedWeakSlack_slack_eq_of_solution
    {R V : Type*} [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V]
    (B : Matrix R V ℚ) (L : Finset R)
    (z : V ⊕ L → ℚ) (b : R → ℚ)
    (hz : (selectedWeakSlackMatrix B L).mulVec z = b)
    (l : L) :
    z (.inr l) = (∑ v, B l.val v * z (.inl v)) - b l.val := by
  classical
  have hl := congrFun hz l.val
  have hsum : (selectedWeakSlackMatrix B L).mulVec z l.val =
      (∑ v, B l.val v * z (.inl v)) - z (.inr l) := by
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type]
    simp only [selectedWeakSlackMatrix]
    rw [Fintype.sum_eq_single l]
    · simp [sub_eq_add_neg]
    · intro k hne
      have hval : l.val ≠ k.val := by
        intro hv
        apply hne
        exact Subtype.ext hv.symm
      simp [hval]
  rw [hsum] at hl
  linarith

/-- Full selected-basis vector computed using only the small Cramer matrix
and direct slack-row residuals. -/
def weakSlackReducedBasisCandidate {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r) : S → ℚ :=
  let y := weakSlackReducedVariableCandidate A b S hcard
  let B := weakSelectedVariableMatrix A (weakBasisVariableColumns S)
  fun j => match weakBasisSplitEquiv S j with
    | .inl v => y v
    | .inr l => (∑ v, B l.val v * y v) - b l.val

/-- Whenever an independent full basis carries a solution, the executable
reduced candidate reconstructs that solution exactly. -/
theorem weakSlackReducedBasisCandidate_eq_of_solution {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℚ) (b : Fin r → ℚ)
    (S : Finset (Fin (c + c + r))) (hcard : S.card = r)
    (hLI : LinearIndependent ℚ
      (standardRestrictedMatrix (weakSlackFinMatrix A) S).col)
    (z : S → ℚ)
    (hz : (standardRestrictedMatrix (weakSlackFinMatrix A) S).mulVec z = b) :
    weakSlackReducedBasisCandidate A b S hcard = z := by
  let e := weakBasisSplitEquiv S
  let B := weakSelectedVariableMatrix A (weakBasisVariableColumns S)
  let w : weakBasisVariableColumns S ⊕ weakBasisSlackRows S → ℚ := z ∘ e.symm
  have hw : (selectedWeakSlackMatrix B (weakBasisSlackRows S)).mulVec w = b := by
    rw [← weakBasisSplit_matrix A S]
    simpa [w, e, Matrix.submatrix_mulVec_equiv, Function.comp_def] using hz
  have hy := weakSlackReducedVariableCandidate_eq_of_solution
    A b S hcard hLI z hz
  have hyv (v : weakBasisVariableColumns S) :
      weakSlackReducedVariableCandidate A b S hcard v = w (.inl v) := by
    exact congrFun hy v
  funext j
  cases hj : e j with
  | inl v =>
      have hje : e.symm (.inl v) = j := by
        simpa [hj] using e.symm_apply_apply j
      calc
        weakSlackReducedBasisCandidate A b S hcard j =
            weakSlackReducedVariableCandidate A b S hcard v := by
          simp [weakSlackReducedBasisCandidate, e, hj]
        _ = w (.inl v) := hyv v
        _ = z j := by simp [w, e, hje]
  | inr l =>
      have hl := selectedWeakSlack_slack_eq_of_solution
        B (weakBasisSlackRows S) w b hw l
      have hje : e.symm (.inr l) = j := by
        simpa [hj] using e.symm_apply_apply j
      calc
        weakSlackReducedBasisCandidate A b S hcard j =
            (∑ v, B l.val v *
              weakSlackReducedVariableCandidate A b S hcard v) - b l.val := by
          simp [weakSlackReducedBasisCandidate, e, hj, B]
        _ = (∑ v, B l.val v * w (.inl v)) - b l.val := by
          simp_rw [hyv]
        _ = w (.inr l) := hl.symm
        _ = z j := by simp [w, e, hje]

end FairDivision.FE
