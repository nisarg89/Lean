import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramLeaves

/-!
# Closed resources for the literal patched field and sign-label Programs

The resource certificate has no runtime, evaluator, literal-height, pointer
oracle or expression-size premise. It concerns the actual instruction arrays
constructed from the actual two scoped Boolean circuits. Raw widths include
all crossproducts before cancellation and every unselected branch.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE
open scoped BigOperators

variable {N gs gp : ℕ}

noncomputable def fieldRawWidth (N M : ℕ) : ℕ :=
  coordinateNodePolynomial.eval N * (M.size + 2 + literalBudget N + 3)

noncomputable def labelRawWidth (N M : ℕ) : ℕ :=
  (coordinateNodePolynomial.eval N + 2) * (M.size + 2 + literalBudget N + 3)

noncomputable def labelOperationBound (N gs gp : ℕ) : ℕ :=
  labelCellPolynomial.eval N * (gs + gp + 1)

theorem fixedProgram_rawBound (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    (fixedProgram C source).RawBound (M.size + 2) (fieldRawWidth N M) := by
  apply Expression.vectorCompile_rawBound _ _ _
  · have hp := Expression.nodeCount_positive (fixedExpression C source 0)
    have hc := fixedExpression_count C source 0
    have hl : 1 ≤ M.size + 2 + literalBudget N + 3 := by omega
    dsimp [fieldRawWidth]
    nlinarith
  · intro i
    exact (Expression.rawWidthBudget_le_nodes _ _ _ (fixedExpression_literalsBounded C source i)).trans
      (Nat.mul_le_mul_right _ (fixedExpression_count C source i))

theorem labelProgram_rawBound (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    (labelProgram C source).RawBound (M.size + 2) (labelRawWidth N M) := by
  apply Expression.vectorCompile_rawBound _ _ _
  · dsimp [labelRawWidth]
    have : 1 ≤ M.size + 2 + literalBudget N + 3 := by omega
    nlinarith
  · intro i
    exact (Expression.rawWidthBudget_le_nodes _ _ _ (labelExpression_literalsBounded C source i)).trans
      (Nat.mul_le_mul_right _ (labelExpression_count C source i))

theorem fixedProgram_rawWidth_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    (fixedProgram C source).program.rawWidth (M.size + 2) ≤ fieldRawWidth N M :=
  Fragment.rawWidth_le_of_rawBound _ (fixedProgram_rawBound C source M)

theorem labelProgram_rawWidth_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    (labelProgram C source).program.rawWidth (M.size + 2) ≤ labelRawWidth N M :=
  Fragment.rawWidth_le_of_rawBound _ (labelProgram_rawBound C source M)

theorem labelProgram_operationCost_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    (labelProgram C source).program.operationCost ≤ labelOperationBound N gs gp := by
  rw [labelProgram, Expression.vectorCompile_operationCost]
  calc
    _ ≤ ∑ i : Fin (3 * N + 1), (labelExpression C source i).nodeCount * (gs + gp + 1) :=
      Finset.sum_le_sum (fun i _ => Expression.operationCost_le_nodes _ _
        (labelExpression_circuitsBounded C source i))
    _ ≤ ∑ _i : Fin (3 * N + 1), (coordinateNodePolynomial.eval N + 2) * (gs + gp + 1) :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (labelExpression_count C source i))
    _ = labelOperationBound N gs gp := by
      simp [labelOperationBound, labelCellPolynomial, Nat.mul_assoc]

/-- A single size parameter can majorize dimension, mesh bit length and both
actual pointer gate arrays. The exhibited polynomials are independent of the
circuits' contents and of the source label. -/
def resourceIndex (N M gs gp : ℕ) : ℕ := N + M.size + gs + gp + 1

noncomputable def rawWidthPolynomial : Polynomial ℕ :=
  (coordinateNodePolynomial + 2) * (4 * Polynomial.X + 105)

noncomputable def operationPolynomial : Polynomial ℕ := labelCellPolynomial * (Polynomial.X + 1)

private theorem coordinateNodePolynomial_mono : Monotone (fun n => coordinateNodePolynomial.eval n) := by
  intro a b hab
  change coordinateNodePolynomial.eval a ≤ coordinateNodePolynomial.eval b
  rw [coordinateNodePolynomial_eval, coordinateNodePolynomial_eval]
  simp only [Budget.field, Budget.entrance, Budget.radius, Budget.normal, Budget.upper,
    Budget.candidate, Budget.keep, Budget.active, Budget.tube, Budget.phase, Budget.piece,
    Budget.ordinary, Budget.routine, Budget.edge, Budget.cap, Budget.corner,
    Budget.straight, Budget.parameter, Budget.atomic, Budget.neighbor]
  gcongr

private theorem labelCellPolynomial_mono : Monotone (fun n => labelCellPolynomial.eval n) := by
  intro a b hab
  simp only [labelCellPolynomial, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right (coordinateNodePolynomial_mono hab) 2)

theorem labelRawWidth_le_polynomial (N M gs gp : ℕ) :
    labelRawWidth N M ≤ rawWidthPolynomial.eval (resourceIndex N M gs gp) := by
  let L := resourceIndex N M gs gp
  have hN : N ≤ L := by dsimp [L, resourceIndex]; omega
  have hM : M.size ≤ L := by dsimp [L, resourceIndex]; omega
  have hNodes := coordinateNodePolynomial_mono hN
  simp only [labelRawWidth, rawWidthPolynomial, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_X, literalBudget]
  exact Nat.mul_le_mul (Nat.add_le_add_right hNodes 2) (by omega)

theorem labelOperationBound_le_polynomial (N M gs gp : ℕ) :
    labelOperationBound N gs gp ≤ operationPolynomial.eval (resourceIndex N M gs gp) := by
  let L := resourceIndex N M gs gp
  have hN : N ≤ L := by dsimp [L, resourceIndex]; omega
  have hG : gs + gp ≤ L := by dsimp [L, resourceIndex]; omega
  simp only [labelOperationBound, operationPolynomial, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul (labelCellPolynomial_mono hN) (Nat.add_le_add_right hG 1)

/-- The closed actual-array resource certificate consumed by the AIG compiler. -/
theorem labelProgram_resources (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    (labelProgram C source).program.WellScoped ∧
    (labelProgram C source).cells ≤ labelCellPolynomial.eval N ∧
    (labelProgram C source).program.rawWidth (M.size + 2) ≤ labelRawWidth N M ∧
    (labelProgram C source).program.operationCost ≤ labelOperationBound N gs gp :=
  ⟨(labelProgram C source).scoped, labelProgram_cells_le C source,
    labelProgram_rawWidth_le C source M, labelProgram_operationCost_le C source⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
