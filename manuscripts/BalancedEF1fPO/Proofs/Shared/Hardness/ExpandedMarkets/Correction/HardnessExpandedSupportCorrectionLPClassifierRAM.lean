import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPFlatCode
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatIndexRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed physical classifier for the source correction LP

The row-major cursor is split into matrix, right-side, and objective
segments.  Quota and local-entry row banks use fixed arithmetic.  The
support row alone reads the Boolean allowed-edge table; all rational
values are supplied by the first LP answer's source bank.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax808846Proofs.Imp

private def emitLiteral (kind : ℕ) : Com :=
  .assign "fe.entry.kind" (.lit kind)

private def emitBank (index : Expr) (negative : ℕ) : Com :=
  .seq (.assign "fe.bank.index" index)
    (.seq (.assign "fe.bank.negative" (.lit negative))
      (.assign "fe.entry.kind" (.lit 3)))

/-- Decode one row-major source entry into its row and good. -/
private def decodeLocalEntryRAM : Com :=
  .seq (.assign "fe.local.entry"
      (.div (.var "fe.local.offset") (.lit 3)))
    (.seq (.assign "fe.local.kind"
        (.sub (.var "fe.local.offset")
          (.mul (.var "fe.local.entry") (.lit 3))))
      (.seq (.assign "fe.local.i"
          (.div (.var "fe.local.entry") (.var "fe.n")))
        (.assign "fe.local.g"
          (.sub (.var "fe.local.entry")
            (.mul (.var "fe.local.i") (.var "fe.n"))))))

/-- Decode one of the four unit quota rows. -/
private def decodeQuotaRowRAM : Com :=
  .seq (.assign "fe.quota.i"
      (.div (.var "fe.row") (.lit 4)))
    (.assign "fe.quota.kind"
      (.sub (.var "fe.row")
        (.mul (.var "fe.quota.i") (.lit 4))))

/-- Decode the two blocks of row-major primal variables. -/
private def decodeVariableRAM : Com :=
  .seq (.assign "fe.var.slack"
      (.div (.var "fe.col") (.var "fe.n2")))
    (.seq (.assign "fe.var.entry"
        (.sub (.var "fe.col")
          (.mul (.var "fe.var.slack") (.var "fe.n2"))))
      (.seq (.assign "fe.var.i"
          (.div (.var "fe.var.entry") (.var "fe.n")))
        (.assign "fe.var.g"
          (.sub (.var "fe.var.entry")
            (.mul (.var "fe.var.i") (.var "fe.n"))))))

/-- Literal coefficient in a quota row. -/
private def quotaMatrixClassifierRAM : Com :=
  .ite (.eq (.var "fe.var.slack") (.lit 1))
    (emitLiteral 0)
    (.ite (.lt (.var "fe.quota.kind") (.lit 2))
      (.ite (.eq (.var "fe.var.g") (.var "fe.quota.i"))
        (.ite (.eq (.var "fe.quota.kind") (.lit 0))
          (emitLiteral 1) (emitLiteral 2))
        (emitLiteral 0))
      (.ite (.eq (.var "fe.var.i") (.var "fe.quota.i"))
        (.ite (.eq (.var "fe.quota.kind") (.lit 2))
          (emitLiteral 1) (emitLiteral 2))
        (emitLiteral 0)))

/-- Literal coefficient in one local support or distance row. -/
private def localMatrixClassifierRAM : Com :=
  .ite (.eq (.var "fe.var.entry") (.var "fe.local.entry"))
    (.ite (.eq (.var "fe.var.slack") (.lit 1))
      (.ite (.eq (.var "fe.local.kind") (.lit 0))
        (emitLiteral 0) (emitLiteral 2))
      (.ite (.eq (.var "fe.local.kind") (.lit 0))
        (.ite (.eq (.get "fe.allowed" (.var "fe.local.entry"))
            (.lit 1))
          (emitLiteral 0) (emitLiteral 1))
        (.ite (.eq (.var "fe.local.kind") (.lit 1))
          (emitLiteral 1) (emitLiteral 2))))
    (emitLiteral 0)

/-- The matrix branch of the one fixed flat classifier. -/
def correctionLPMatrixClassifierRAM : Com :=
  .seq decodeVariableRAM
    (.ite (.lt (.var "fe.row")
        (.mul (.var "fe.n") (.lit 4)))
      (.seq decodeQuotaRowRAM quotaMatrixClassifierRAM)
      (.ite (.lt (.var "fe.row")
          (.add (.mul (.var "fe.n") (.lit 4))
            (.mul (.var "fe.n2") (.lit 3))))
        (.seq (.assign "fe.local.offset"
            (.sub (.var "fe.row")
              (.mul (.var "fe.n") (.lit 4))))
          (.seq decodeLocalEntryRAM localMatrixClassifierRAM))
        (.ite (.eq (.var "fe.var.slack") (.lit 1))
          (emitLiteral 1) (emitLiteral 0))))

/-- Right-side literals and source-bank positions. -/
def correctionLPBoundClassifierRAM : Com :=
  .ite (.lt (.var "fe.row")
      (.mul (.var "fe.n") (.lit 4)))
    (.seq decodeQuotaRowRAM
      (.ite (.eq (.var "fe.quota.kind") (.lit 0))
        (emitLiteral 1)
        (.ite (.eq (.var "fe.quota.kind") (.lit 2))
          (emitLiteral 1) (emitLiteral 2))))
    (.ite (.lt (.var "fe.row")
        (.add (.mul (.var "fe.n") (.lit 4))
          (.mul (.var "fe.n2") (.lit 3))))
      (.seq (.assign "fe.local.offset"
          (.sub (.var "fe.row")
            (.mul (.var "fe.n") (.lit 4))))
        (.seq decodeLocalEntryRAM
          (.ite (.eq (.var "fe.local.kind") (.lit 0))
            (emitLiteral 0)
            (.ite (.eq (.var "fe.local.kind") (.lit 2))
              (emitBank (.var "fe.local.entry") 1)
              (emitBank (.var "fe.local.entry") 0)))))
      (emitBank (.var "fe.n2") 0))

/-- One fixed physical command sets the descriptor for a flat slot. -/
def correctionLPFlatClassifierRAM : Com :=
  .seq FairDivision.FE.comparisonLaxFlatIndexRAM
    (.ite (.eq (.var "fe.segment") (.lit 0))
      correctionLPMatrixClassifierRAM
      (.ite (.eq (.var "fe.segment") (.lit 1))
        correctionLPBoundClassifierRAM
        (emitLiteral 0)))

/-- Pure numeric matrix classifier for later IMP+ refinement. -/
def matrixNumericCode
    (n row col : ℕ) (allowed : ℕ → Bool) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  let n2 := n * n
  let isSlack := n2 ≤ col
  let entry := if isSlack then col - n2 else col
  let vi := entry / n
  let vg := entry % n
  if row < n * 4 then
    let qi := row / 4
    let kind := row % 4
    if isSlack then ⟨0, 0, 0⟩
    else if kind < 2 then
      if vg = qi then
        if kind = 0 then ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩
      else ⟨0, 0, 0⟩
    else if vi = qi then
      if kind = 2 then ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩
    else ⟨0, 0, 0⟩
  else if row < n * 4 + n2 * 3 then
    let «local» := row - n * 4
    let localEntry := «local» / 3
    let kind := «local» % 3
    if entry = localEntry then
      if isSlack then
        if kind = 0 then ⟨0, 0, 0⟩ else ⟨2, 0, 0⟩
      else if kind = 0 then
        if allowed localEntry then ⟨0, 0, 0⟩
        else ⟨1, 0, 0⟩
      else if kind = 1 then ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩
    else ⟨0, 0, 0⟩
  else if isSlack then ⟨1, 0, 0⟩
  else ⟨0, 0, 0⟩

/-- Pure numeric code for every flat correction datum. -/
def flatNumericCode (n t : ℕ)
    (allowed : ℕ → Bool) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  let n2 := n * n
  let rows := n * 4 + n2 * 3 + 1
  let cols := n2 + n2
  if t < rows * cols then
    matrixNumericCode n (t / cols) (t % cols) allowed
  else if t < rows * cols + rows then
    let row := t - rows * cols
    if row < n * 4 then
      if row % 4 = 0 ∨ row % 4 = 2 then
        ⟨1, 0, 0⟩ else ⟨2, 0, 0⟩
    else if row < n * 4 + n2 * 3 then
      let «local» := row - n * 4
      if «local» % 3 = 0 then ⟨0, 0, 0⟩
      else ⟨3, «local» / 3,
        if «local» % 3 = 1 then 0 else 1⟩
    else ⟨3, n2, 0⟩
  else ⟨0, 0, 0⟩

end SupportCorrectionLP
end FairDivision.FE.Hardness
