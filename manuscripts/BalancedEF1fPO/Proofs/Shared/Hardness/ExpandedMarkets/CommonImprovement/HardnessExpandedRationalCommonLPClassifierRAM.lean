import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonLPFlatCode
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatIndexRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed physical classifier for the common-gain LP flat array

The row-major cursor is split into matrix, right-side, and objective
segments by the shared FE index command.  The fixed branch tree below
sets the literal or signed source-bank descriptor for every segment.
It is independent of the number of copied buyers and goods.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalCommonLP

open Lax808846Proofs.Imp

private def emitLiteral (kind : ℕ) : Com :=
  .assign "fe.entry.kind" (.lit kind)

private def emitBank (index : Expr) (negative : ℕ) : Com :=
  .seq (.assign "fe.bank.index" index)
    (.seq (.assign "fe.bank.negative" (.lit negative))
      (.assign "fe.entry.kind" (.lit 3)))

/-- Decode one allocation variable into its buyer and good indices. -/
def decodeAllocationVarRAM : Com :=
  .seq (.assign "fe.agent"
    (.div (.var "fe.col") (.var "fe.a")))
    (.assign "fe.good"
      (.sub (.var "fe.col")
        (.mul (.var "fe.agent") (.var "fe.a"))))

/-- Matrix coefficients for the three common-LP row banks. -/
def commonLPMatrixClassifierRAM : Com :=
  .ite (.lt (.var "fe.col") (.var "fe.a2"))
    (.seq decodeAllocationVarRAM
      (.ite (.lt (.var "fe.row") (.var "fe.a"))
        (.ite (.eq (.var "fe.row") (.var "fe.agent"))
          (emitLiteral 1) (emitLiteral 0))
        (.ite (.lt (.var "fe.row") (.var "fe.twoa"))
          (.ite (.eq
              (.sub (.var "fe.row") (.var "fe.a"))
              (.var "fe.good"))
            (emitLiteral 1) (emitLiteral 0))
          (.ite (.eq
              (.sub (.var "fe.row") (.var "fe.twoa"))
              (.var "fe.agent"))
            (emitBank
              (.add (.mul (.var "fe.agent") (.var "fe.a"))
                (.var "fe.good")) 1)
            (emitLiteral 0)))))
    (.ite (.lt (.var "fe.row") (.var "fe.twoa"))
      (emitLiteral 0)
      (.ite (.eq (.var "fe.col")
          (.add (.var "fe.a2") (.lit 1)))
        (emitLiteral 1) (emitLiteral 2)))

/-- The first two right-side row banks are one; a gain row reads the
negative incumbent utility from the bank tail. -/
def commonLPBoundClassifierRAM : Com :=
  .ite (.lt (.var "fe.row") (.var "fe.twoa"))
    (emitLiteral 1)
    (emitBank
      (.add (.var "fe.a2")
        (.sub (.var "fe.row") (.var "fe.twoa"))) 1)

/-- Objective zero on allocations, minus one on the negative gain,
and plus one on the positive gain. -/
def commonLPObjectiveClassifierRAM : Com :=
  .ite (.lt (.var "fe.col") (.var "fe.a2"))
    (emitLiteral 0)
    (.ite (.eq (.var "fe.col")
        (.add (.var "fe.a2") (.lit 1)))
      (emitLiteral 1) (emitLiteral 2))

/-- One fixed IMP+ command classifies any flat LP datum. -/
def commonLPFlatClassifierRAM : Com :=
  .seq FairDivision.FE.comparisonLaxFlatIndexRAM
    (.ite (.eq (.var "fe.segment") (.lit 0))
      commonLPMatrixClassifierRAM
      (.ite (.eq (.var "fe.segment") (.lit 1))
        commonLPBoundClassifierRAM
        commonLPObjectiveClassifierRAM))

/-- Pure numeric meaning of the physical classifier's matrix branch. -/
def matrixNumericCode (A row col : ℕ) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  if col < A * A then
    let agent := col / A
    let good := col % A
    if row < A then
      if row = agent then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
    else if row < 2 * A then
      if row - A = good then ⟨1, 0, 0⟩
      else ⟨0, 0, 0⟩
    else if row - 2 * A = agent then
      ⟨3, agent * A + good, 1⟩
    else ⟨0, 0, 0⟩
  else if row < 2 * A then ⟨0, 0, 0⟩
  else if col = A * A + 1 then ⟨1, 0, 0⟩
  else ⟨2, 0, 0⟩

/-- Pure numeric meaning of every flat classifier branch. -/
def flatNumericCode (A t : ℕ) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  let rows := 3 * A
  let cols := A * A + 2
  if t < rows * cols then
    matrixNumericCode A (t / cols) (t % cols)
  else if t < rows * cols + rows then
    let row := t - rows * cols
    if row < 2 * A then ⟨1, 0, 0⟩
    else ⟨3, A * A + (row - 2 * A), 1⟩
  else
    let col := t - (rows * cols + rows)
    if col < A * A then ⟨0, 0, 0⟩
    else if col = A * A + 1 then ⟨1, 0, 0⟩
    else ⟨2, 0, 0⟩

end RationalCommonLP
end FairDivision.FE.Hardness
