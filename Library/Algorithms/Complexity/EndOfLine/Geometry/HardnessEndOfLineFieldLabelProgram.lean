import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramResources
import ArithmeticPrograms.CircuitCompiler.RationalCircuitProgramBuilderResources

/-!
# Literal Boolean fraction outputs for the patched EOL field labels

The label Program includes each zero comparison as an actual final
instruction. Its raw result is exactly `Fraction.ofBool`, so a Boolean
compiler reads its numerator bit zero directly.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE
open scoped BigOperators

variable {N gs gp : ℕ}

def fixedExpression (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Fin (3 * N + 1) → Expression (3 * N + 1) :=
  field C (literalNode source) Expression.coordinate (.literal (1 / 100)) (.literal (1 / 10000))

def labelExpression (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (i : Fin (3 * N + 1)) : Expression (3 * N + 1) :=
  .leq (.literal 0) (fixedExpression C source i)

def fixedProgram (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Fragment (3 * N + 1) (3 * N + 1) := Expression.vectorCompile (fixedExpression C source)

def labelProgram (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    Fragment (3 * N + 1) (3 * N + 1) := Expression.vectorCompile (labelExpression C source)

theorem fixedExpression_count (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    CountBound (fixedExpression C source) (coordinateNodePolynomial.eval N) := fixed_field_count C source

theorem labelExpression_count (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    CountBound (labelExpression C source) (coordinateNodePolynomial.eval N + 2) := by
  intro i
  have hi := fixedExpression_count C source i
  simp only [labelExpression, Expression.nodeCount]
  omega

noncomputable def labelCellPolynomial : Polynomial ℕ :=
  (3 * Polynomial.X + 1) * (coordinateNodePolynomial + 2)

theorem fixedProgram_cells_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    (fixedProgram C source).cells ≤ programCellPolynomial.eval N := by
  rw [fixedProgram, Expression.vectorCompile_cells]
  calc
    _ ≤ ∑ _i : Fin (3 * N + 1), coordinateNodePolynomial.eval N :=
      Finset.sum_le_sum (fun i _ => fixedExpression_count C source i)
    _ = programCellPolynomial.eval N := by simp [programCellPolynomial]

theorem labelProgram_cells_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    (labelProgram C source).cells ≤ labelCellPolynomial.eval N := by
  rw [labelProgram, Expression.vectorCompile_cells]
  calc
    _ ≤ ∑ _i : Fin (3 * N + 1), (coordinateNodePolynomial.eval N + 2) :=
      Finset.sum_le_sum (fun i _ => labelExpression_count C source i)
    _ = labelCellPolynomial.eval N := by simp [labelCellPolynomial]

/-- Exact rational field semantics of the actual fixed-scale Program. -/
theorem fixedProgram_evalGrid (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (M : ℕ) (hM : 2 ≤ M) (x : Fin (3 * N + 1) → Fin M) (i : Fin (3 * N + 1)) :
    ((fixedProgram C E.source).program.evalGrid M hM x i).value =
      SourcePatchedGlobalField.field E (fun j => (x j).val / (M - 1 : ℕ))
        (1 / 100) (1 / 10000) i := by
  exact program_evalGrid C E hP hS (1 / 100) (1 / 10000) M hM x i

/-- The comparison itself is inside the shared Program, not an informal
postprocessing convention. -/
theorem labelProgram_evalGrid (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (M : ℕ) (hM : 2 ≤ M) (x : Fin (3 * N + 1) → Fin M) (i : Fin (3 * N + 1)) :
    (labelProgram C E.source).program.evalGrid M hM x i =
      Fraction.ofBool (decide (0 ≤ SourcePatchedGlobalField.field E
        (fun j => (x j).val / (M - 1 : ℕ)) (1 / 100) (1 / 10000) i)) := by
  have h := fixedProgram_evalGrid C E hP hS M hM x i
  simp only [labelProgram, Program.evalGrid, Expression.vectorCompile_eval,
    labelExpression, Expression.eval, Fraction.value_ofRat]
  simpa only [fixedProgram, Program.evalGrid, Expression.vectorCompile_eval] using
    congrArg (fun q : ℚ => Fraction.ofBool (decide (0 ≤ q))) h

theorem labelProgram_output_raw (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (input : Fin (3 * N + 1) → Fraction) (i : Fin (3 * N + 1)) :
    (labelProgram C source).program.eval input i = Fraction.ofBool
      (decide (0 ≤ ((fixedExpression C source i).eval input).value)) := by
  simp [labelProgram, Expression.vectorCompile_eval, labelExpression, Expression.eval]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
