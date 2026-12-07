import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPFlatCode
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxFlatIndexRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed physical classifier for the source-column LP

One flat cursor addresses a column quota, entry restriction, buyer
surplus/price row, total surplus row, right side, or objective.  The
command uses only fixed arithmetic, one allowed-edge bit read, and
at most one rational source-bank descriptor.  Its syntax is independent
of the market dimension.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp

private def emitLiteral (kind : ℕ) : Com :=
  .assign "fe.entry.kind" (.lit kind)

private def emitBank (index : Expr) (negative : ℕ) : Com :=
  .seq (.assign "fe.bank.index" index)
    (.seq (.assign "fe.bank.negative" (.lit negative))
      (.assign "fe.entry.kind" (.lit 3)))

/-- Split the matrix variable column into completed-entry and
row-surplus banks. -/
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

/-- Decode one column-quota row into good and sign. -/
private def decodeColumnRowRAM : Com :=
  .seq (.assign "fe.column.g"
      (.div (.var "fe.row") (.lit 2)))
    (.assign "fe.column.sign"
      (.sub (.var "fe.row")
        (.mul (.var "fe.column.g") (.lit 2))))

/-- Decode one entry restriction into row-major entry and kind. -/
private def decodeEntryRowRAM : Com :=
  .seq (.assign "fe.entry.offset"
      (.sub (.var "fe.row")
        (.mul (.var "fe.n") (.lit 2))))
    (.seq (.assign "fe.entry.cell"
        (.div (.var "fe.entry.offset") (.lit 2)))
      (.assign "fe.entry.restriction"
        (.sub (.var "fe.entry.offset")
          (.mul (.var "fe.entry.cell") (.lit 2)))))

/-- Decode a row surplus or row expenditure cap. -/
private def decodeBuyerRowRAM : Com :=
  .seq (.assign "fe.buyer.offset"
      (.sub (.var "fe.row")
        (.add (.mul (.var "fe.n") (.lit 2))
          (.mul (.var "fe.n2") (.lit 2)))))
    (.seq (.assign "fe.buyer.i"
        (.div (.var "fe.buyer.offset") (.lit 2)))
      (.assign "fe.buyer.kind"
        (.sub (.var "fe.buyer.offset")
          (.mul (.var "fe.buyer.i") (.lit 2)))))

private def columnMatrixClassifierRAM : Com :=
  .seq decodeColumnRowRAM
    (.ite (.eq (.var "fe.var.slack") (.lit 1))
      (emitLiteral 0)
      (.ite (.eq (.var "fe.var.g")
          (.var "fe.column.g"))
        (.ite (.eq (.var "fe.column.sign") (.lit 0))
          (emitLiteral 1) (emitLiteral 2))
        (emitLiteral 0)))

private def entryMatrixClassifierRAM : Com :=
  .seq decodeEntryRowRAM
    (.ite (.eq (.var "fe.var.slack") (.lit 1))
      (emitLiteral 0)
      (.ite (.eq (.var "fe.var.entry")
          (.var "fe.entry.cell"))
        (.ite (.eq (.var "fe.entry.restriction")
            (.lit 0))
          (emitLiteral 2)
          (.ite (.eq (.get "fe.allowed"
              (.var "fe.entry.cell")) (.lit 1))
            (emitLiteral 0) (emitLiteral 1)))
        (emitLiteral 0)))

private def buyerMatrixClassifierRAM : Com :=
  .seq decodeBuyerRowRAM
    (.ite (.eq (.var "fe.var.slack") (.lit 1))
      (.ite (.eq (.var "fe.var.entry")
          (.var "fe.buyer.i"))
        (.ite (.eq (.var "fe.buyer.kind") (.lit 0))
          (emitLiteral 2) (emitLiteral 0))
        (emitLiteral 0))
      (.ite (.eq (.var "fe.var.i")
          (.var "fe.buyer.i"))
        (.ite (.eq (.var "fe.buyer.kind") (.lit 0))
          (emitLiteral 1)
          (emitBank
            (.add (.var "fe.n2") (.var "fe.var.g")) 0))
        (emitLiteral 0)))

private def matrixClassifierRAM : Com :=
  .seq decodeVariableRAM
    (.ite (.lt (.var "fe.row")
        (.mul (.var "fe.n") (.lit 2)))
      columnMatrixClassifierRAM
      (.ite (.lt (.var "fe.row")
          (.add (.mul (.var "fe.n") (.lit 2))
            (.mul (.var "fe.n2") (.lit 2))))
        entryMatrixClassifierRAM
        (.ite (.lt (.var "fe.row")
            (.add
              (.add (.mul (.var "fe.n") (.lit 2))
                (.mul (.var "fe.n2") (.lit 2)))
              (.mul (.var "fe.n") (.lit 2))))
          buyerMatrixClassifierRAM
          (.ite (.eq (.var "fe.var.slack") (.lit 1))
            (emitLiteral 1) (emitLiteral 0)))))

private def boundClassifierRAM : Com :=
  .ite (.lt (.var "fe.row")
      (.mul (.var "fe.n") (.lit 2)))
    (.seq decodeColumnRowRAM
      (.ite (.eq (.var "fe.column.sign") (.lit 0))
        (emitLiteral 1) (emitLiteral 2)))
    (.ite (.lt (.var "fe.row")
        (.add (.mul (.var "fe.n") (.lit 2))
          (.mul (.var "fe.n2") (.lit 2))))
      (.seq decodeEntryRowRAM
        (.ite (.eq (.var "fe.entry.restriction")
            (.lit 0))
          (emitBank (.var "fe.entry.cell") 1)
          (emitLiteral 0)))
      (.ite (.lt (.var "fe.row")
          (.add
            (.add (.mul (.var "fe.n") (.lit 2))
              (.mul (.var "fe.n2") (.lit 2)))
            (.mul (.var "fe.n") (.lit 2))))
        (.seq decodeBuyerRowRAM
          (.ite (.eq (.var "fe.buyer.kind") (.lit 0))
            (emitLiteral 1)
            (emitBank
              (.add
                (.add (.var "fe.n2") (.var "fe.n"))
                (.var "fe.buyer.i")) 0)))
        (emitBank
          (.add (.var "fe.n2")
            (.mul (.var "fe.n") (.lit 2))) 0)))

/-- Fixed physical descriptor command for one flat LP datum. -/
def columnLPFlatClassifierRAM : Com :=
  .seq FairDivision.FE.comparisonLaxFlatIndexRAM
    (.ite (.eq (.var "fe.segment") (.lit 0))
      matrixClassifierRAM
      (.ite (.eq (.var "fe.segment") (.lit 1))
        boundClassifierRAM
        (emitLiteral 0)))

/-- Pure numeric coefficient selector, matching the physical branch
layout.  The only nonliteral matrix value is a source price. -/
def matrixNumericCode
    (n row col : ℕ) (allowed : ℕ → Bool) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  let n2 := n * n
  let isSlack := n2 ≤ col
  let entry := if isSlack then col - n2 else col
  let vi := entry / n
  let vg := entry % n
  if row < n * 2 then
    let g := row / 2
    let sign := row % 2
    if isSlack then ⟨0, 0, 0⟩
    else if vg = g then
      if sign = 0 then ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩
    else ⟨0, 0, 0⟩
  else if row < n * 2 + n2 * 2 then
    let off := row - n * 2
    let cell := off / 2
    let kind := off % 2
    if isSlack then ⟨0, 0, 0⟩
    else if entry = cell then
      if kind = 0 then ⟨2, 0, 0⟩
      else if allowed cell then ⟨0, 0, 0⟩
      else ⟨1, 0, 0⟩
    else ⟨0, 0, 0⟩
  else if row < n * 2 + n2 * 2 + n * 2 then
    let off := row - (n * 2 + n2 * 2)
    let buyer := off / 2
    let kind := off % 2
    if isSlack then
      if entry = buyer ∧ kind = 0 then ⟨2, 0, 0⟩
      else ⟨0, 0, 0⟩
    else if vi = buyer then
      if kind = 0 then ⟨1, 0, 0⟩
      else ⟨3, n2 + vg, 0⟩
    else ⟨0, 0, 0⟩
  else if isSlack then ⟨1, 0, 0⟩
  else ⟨0, 0, 0⟩

/-- Pure numeric descriptor for matrix, bound, and objective slots. -/
def flatNumericCode (n t : ℕ)
    (allowed : ℕ → Bool) :
    FairDivision.FE.ComparisonLaxNumericCode :=
  let n2 := n * n
  let rows := n * 2 + n2 * 2 + n * 2 + 1
  let cols := n2 + n
  if t < rows * cols then
    matrixNumericCode n (t / cols) (t % cols) allowed
  else if t < rows * cols + rows then
    let row := t - rows * cols
    if row < n * 2 then
      if row % 2 = 0 then ⟨1, 0, 0⟩
      else ⟨2, 0, 0⟩
    else if row < n * 2 + n2 * 2 then
      let off := row - n * 2
      if off % 2 = 0 then ⟨3, off / 2, 1⟩
      else ⟨0, 0, 0⟩
    else if row < n * 2 + n2 * 2 + n * 2 then
      let off := row - (n * 2 + n2 * 2)
      if off % 2 = 0 then ⟨1, 0, 0⟩
      else ⟨3, n2 + n + off / 2, 0⟩
    else ⟨3, n2 + n + n, 0⟩
  else ⟨0, 0, 0⟩

end SourceColumnLP
end FairDivision.FE.Hardness
