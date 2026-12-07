import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryQueryExpressions
import Mathlib.Tactic

/-!
# Literal polynomial instruction budgets for the two recovery queries

The expressions below are the counted costs already proved for each
physical routine. Rational heights enter only through `size`, so the
shared expression adapter produces ordinary polynomials in input bit
length. The equalities connect these expressions to the actual fixed
commands, rather than to a unit-cost optimization oracle.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryQueryCosts

open FairDivision.Optimization.NaturalSizeExpression
open RecoveryQueryExpressions

private def n : CostExpression := .dimension

def sourceReader : CostExpression :=
  ((14 + ((36 * .size H + 115) * (n * n) + 24) +
    ((36 * .size H + 115) * (n * n) + 24)) + 2 +
      ((36 * .size H + 115) * n + 24) + ((36 * .size H + 115) * n + 24)) +
  (2 + (71 * (n * n) + 24) + (71 * (n * n) + 24) +
    2 + (71 * n + 24) + 2 + 15 + 6 + 2 + 2)

def matrixApply : CostExpression :=
  (71 * n + 24) + (33 * n + 18 +
    (((4 + ((144 * .size mass + 216 + 4) * n + 12) + 21 + 4) + 4) * n + 8))

def vectorSum (e : Expression) : CostExpression :=
  ((144 * .size (.dotCap e) + 210 + 4) * n + 12) + 12

def selectedDeficit : CostExpression :=
  matrixApply + vectorSum mass + vectorSum 1 + (72 * .size total + 118)

def surplusTotal : CostExpression :=
  matrixApply + (33 * n + 18) + ((72 * .size mass + 160 + 4) * n + 6) + vectorSum (2 * mass)

def columnBudget : CostExpression :=
  selectedDeficit + surplusTotal + (72 * .size budgetOperand + 114)

def rowPriceCap : CostExpression :=
  6 + ((144 * .size priceCap + 216 + 4) * n + 12) +
    6 + 6 + (72 * .size priceCap + 96)

def columnDerived : CostExpression :=
  4 + 2 + (33 * n + 18) + (33 * n + 18) + (33 * n + 18) +
    (2 + (71 * (n * n) + 24) + 2) + ((49 + 4) * n + 6) + columnBudget +
    (72 * .size extraOperand + 82) + ((rowPriceCap + 19 + 4) * n + 6) +
    2 + (33 * 1 + 18) + 21

def columnBank : CostExpression :=
  2 + (33 * (n * n + n + n + 1) + 18) + 2 + (38 * (n * n) + 6) +
    2 + 2 + (44 * n + 6) + 4 + (44 * n + 6) + 2 + 6 + (44 * 1 + 6)

private def columnRowCount : CostExpression := (n * 2 + (n * n) * 2) + (n * 2 + 1)
private def columnVarCount : CostExpression := n * n + n

def columnEntryCount : CostExpression :=
  columnRowCount * columnVarCount + columnRowCount + columnVarCount

def columnQuery : CostExpression :=
  36 + columnBank + 2 + (33 * columnEntryCount + 18) +
    ((549 + 4) * columnEntryCount + 6 + (35 * columnEntryCount + 12))

def fullColumn : CostExpression :=
  sourceReader + (4 + ((47 + 4) * (n * n) + 6) + columnDerived + columnQuery)

def correctionBudget : CostExpression :=
  surplusTotal + (72 * .size correctionOperand + 84) + 2 + (33 * 1 + 18) + 21

def correctionDerived : CostExpression :=
  2 + (33 * n + 18) + (2 + (71 * (n * n) + 24) + 2) + correctionBudget

def correctionBank : CostExpression :=
  2 + (33 * (n * n + 1) + 18) + 2 + (38 * (n * n) + 6) + 2 + 2 + (44 * 1 + 6)

private def correctionRowCount : CostExpression := n * 4 + ((n * n) * 3 + 1)
private def correctionVarCount : CostExpression := n * n + n * n

def correctionEntryCount : CostExpression :=
  correctionRowCount * correctionVarCount + correctionRowCount + correctionVarCount

def correctionQuery : CostExpression :=
  32 + correctionBank + 2 + (33 * correctionEntryCount + 18) +
    ((519 + 4) * correctionEntryCount + 6 + (35 * correctionEntryCount + 12))

def fullCorrection : CostExpression :=
  sourceReader + (4 + ((47 + 4) * (n * n) + 6) + correctionDerived + correctionQuery)

/-- This is the exact source-column instruction budget, not just an
asymptotic estimate. -/
theorem column_cost_eq (N H₀ : ℕ) :
    SourceColumnFreshQueryRAM.programCost N H₀ = fullColumn.eval N H₀ := by
  simp [SourceColumnFreshQueryRAM.programCost, RecoveryDataPortsRAM.programCost,
    CommonPriceInputRAM.programCost, RationalMarketInputRAM.programCost,
    RecoveryDataPortsRAM.preparePortsCost, SourceColumnCompleteQueryRAM.completeColumnQueryCost,
    SourceColumnDerivedDataRAM.prepareColumnDerivedDataCost,
    RecoveryColumnBudgetRAM.columnBudgetCost, RecoverySelectedDeficitRAM.selectedDeficitCost,
    RecoverySelectedDeficitRAM.vectorSumCost, RecoverySurplusTotalRAM.surplusTotalCost,
    SourceColumnLP.rowPriceCapCost, SourceColumnLP.columnLPQueryFromDataCost,
    SourceColumnLP.columnBankAssemblyCost, SourceColumnLP.entryCount,
    SourceColumnLP.row_card, SourceColumnLP.var_card,
    fullColumn, sourceReader, columnDerived, columnBudget, selectedDeficit,
    matrixApply, vectorSum, surplusTotal, rowPriceCap, columnQuery, columnBank,
    columnEntryCount, columnRowCount, columnVarCount, n, CostExpression.eval,
    mass, priceCap, capInput, extraOperand, budgetOperand, surplus, deficit,
    total, maskTotal, selectedTotal, RecoveryQueryExpressions.H, Expression.eval,
    SourceColumnDerivedDataRAM.extraOperandHeight, SourceColumnDerivedDataRAM.capInputHeight,
    RecoveryBudgetHeight.budgetOperandHeight, RecoveryBudgetHeight.surplusHeight,
    RecoveryBudgetHeight.deficitHeight, RecoverySelectedDeficitRAM.totalHeight]

/-- Likewise the correction budget includes its physically calculated
distance radius and the entire exact LP serializer. -/
theorem correction_cost_eq (N H₀ : ℕ) :
    SupportCorrectionFreshQueryRAM.programCost N H₀ = fullCorrection.eval N H₀ := by
  simp [SupportCorrectionFreshQueryRAM.programCost, RecoveryDataPortsRAM.programCost,
    CommonPriceInputRAM.programCost, RationalMarketInputRAM.programCost,
    RecoveryDataPortsRAM.preparePortsCost, SupportCorrectionCompleteQueryRAM.completeCorrectionQueryCost,
    SupportCorrectionCompleteQueryRAM.prepareCorrectionDataCost,
    RecoveryCorrectionBudgetRAM.correctionBudgetArrayCost, RecoverySurplusTotalRAM.surplusTotalCost,
    SupportCorrectionLP.correctionLPQueryFromDataCost, SupportCorrectionLP.correctionBankAssemblyCost,
    SupportCorrectionLP.entryCount, SupportCorrectionLP.row_card, SupportCorrectionLP.var_card,
    fullCorrection, sourceReader, correctionDerived, correctionBudget, surplusTotal,
    matrixApply, vectorSum, correctionQuery, correctionBank, correctionEntryCount,
    correctionRowCount, correctionVarCount, n, CostExpression.eval, correctionOperand,
    surplus, mass, RecoveryQueryExpressions.H, RecoveryQueryExpressions.N, Expression.eval,
    RecoveryCorrectionBudgetRAM.operandHeight, RecoveryBudgetHeight.surplusHeight]

/-- Both literal costs consequently have explicit fixed polynomial bounds. -/
theorem column_cost_le (a : RecoveryQueryExpressions.Input) :
    SourceColumnFreshQueryRAM.programCost a.1.market.1.agents
      (readHeight (Lax759944.BinaryWordEncoding.bitSize (SourceColumnFreshQueryRAM.words a))) ≤
      fullColumn.polynomial.eval (Lax759944.BinaryWordEncoding.bitSize (SourceColumnFreshQueryRAM.words a)) := by
  rw [column_cost_eq]
  apply fullColumn.bound
  · exact (parameters a).1
  · simp [readHeight, Nat.size_pow]

theorem correction_cost_le (a : RecoveryQueryExpressions.Input) :
    SupportCorrectionFreshQueryRAM.programCost a.1.market.1.agents
      (readHeight (Lax759944.BinaryWordEncoding.bitSize (SupportCorrectionFreshQueryRAM.words a))) ≤
      fullCorrection.polynomial.eval (Lax759944.BinaryWordEncoding.bitSize (SupportCorrectionFreshQueryRAM.words a)) := by
  rw [correction_cost_eq]
  apply fullCorrection.bound
  · exact (parameters a).1
  · simp [readHeight, Nat.size_pow]

end RecoveryQueryCosts
end FairDivision.FE.Hardness
