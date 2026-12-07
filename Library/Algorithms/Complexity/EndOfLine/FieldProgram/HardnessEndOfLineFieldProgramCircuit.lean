import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramCertificate
import ArithmeticPrograms.CircuitCompiler.RationalAIGGridCircuit

/-!
# An actual polynomial-size Boolean circuit for the patched EOL field

This is the literal scoped circuit constructed by the shared Std AIG compiler,
not an assertion that a suitable circuit exists. Every grid label is the sign
of the actual six-route patched global field. The resource polynomial charges
the input mesh bit length, both actual pointer circuit arrays, all arithmetic
crossproducts and the verified bit-blaster's literal gate budget.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization
open RationalCircuitProgram
open FairDivision.FE
open FairDivision.FE.Hardness

variable {N gs gp : ℕ}

noncomputable def fieldCircuitGateCount (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) : ℕ :=
  RationalAIGGridCircuit.gateCount (labelProgram C source).program M (labelRawWidth N M)

noncomputable def fieldCircuit (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    StrongSpernerCircuit (3 * N + 1) M (fieldCircuitGateCount C source M) :=
  RationalAIGGridCircuit.source (labelProgram C source).program M (labelRawWidth N M)

/-- One closed natural polynomial for the actual number of Boolean gates. -/
noncomputable def circuitGatePolynomial : Polynomial ℕ :=
  2 * (1 + (3 * Polynomial.X + 1) * Polynomial.X +
    1024 * (40 * (2 * rawWidthPolynomial + 5) ^ 2) * (operationPolynomial + 1) ^ 2)

theorem fieldCircuit_gateCount_le (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) (M : ℕ) :
    fieldCircuitGateCount C source M ≤ circuitGatePolynomial.eval (resourceIndex N M gs gp) := by
  let L := resourceIndex N M gs gp
  have hN : N ≤ L := by dsimp [L, resourceIndex]; omega
  have hM : M.size ≤ L := by dsimp [L, resourceIndex]; omega
  have hWidth := labelRawWidth_le_polynomial N M gs gp
  have hCost := (labelProgram_operationCost_le C source).trans
    (labelOperationBound_le_polynomial N M gs gp)
  change labelRawWidth N M ≤ rawWidthPolynomial.eval L at hWidth
  change (labelProgram C source).program.operationCost ≤ operationPolynomial.eval L at hCost
  have h := RationalAIGGridCircuit.gateCount_bound (labelProgram C source).program M (labelRawWidth N M)
  apply h.trans
  have hInputs : (3 * N + 1) * M.size ≤ (3 * L + 1) * L :=
    Nat.mul_le_mul (by omega) hM
  have hPrimitive : AIGExpression.primitiveBudget (RationalWordFraction.workingWidth (labelRawWidth N M)) ≤
      40 * (2 * rawWidthPolynomial.eval L + 5) ^ 2 := by
    unfold AIGExpression.primitiveBudget RationalWordFraction.workingWidth
    exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega) 2)
  have hOps : ((labelProgram C source).program.operationCost + 1) ^ 2 ≤
      (operationPolynomial.eval L + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hCost 1) 2
  have hArithmetic := Nat.mul_le_mul (Nat.mul_le_mul_left 1024 hPrimitive) hOps
  have hAll := Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add_left hInputs 1) hArithmetic)
  simpa [circuitGatePolynomial, L, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X] using hAll

/-- Exact raw label agreement at every grid point; no circuit-realization
premise remains. P/S equalities identify the supplied circuit representation. -/
theorem fieldCircuit_rawLabel (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (M : ℕ) (hM : 2 ≤ M) (x : Fin (3 * N + 1) → Fin M) (i : Fin (3 * N + 1)) :
    (fieldCircuit C E.source M).rawLabel x i = decide (0 ≤ SourcePatchedGlobalField.field E
      (fun j => (x j).val / (M - 1 : ℕ)) (1 / 100) (1 / 10000) i) := by
  exact RationalAIGGridCircuit.source_rawLabel (labelProgram C E.source).program
    (labelProgram C E.source).scoped M hM (labelRawWidth N M)
    (labelProgram_rawWidth_le C E.source M) _
    (fun y o => labelProgram_evalGrid C E hP hS M hM y o) x i

/-- The literal compiler and its polynomial size bound are packaged together. -/
theorem fieldCircuit_certificate (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (M : ℕ) (hM : 2 ≤ M) :
    fieldCircuitGateCount C E.source M ≤ circuitGatePolynomial.eval (resourceIndex N M gs gp) ∧
    ∀ (x : Fin (3 * N + 1) → Fin M) (i : Fin (3 * N + 1)),
      (fieldCircuit C E.source M).rawLabel x i = decide (0 ≤ SourcePatchedGlobalField.field E
        (fun j => (x j).val / (M - 1 : ℕ)) (1 / 100) (1 / 10000) i) :=
  ⟨fieldCircuit_gateCount_le C E.source M, fieldCircuit_rawLabel C E hP hS M hM⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
