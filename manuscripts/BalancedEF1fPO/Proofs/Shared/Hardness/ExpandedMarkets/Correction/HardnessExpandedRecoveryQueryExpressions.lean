import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPFreshQueryRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPFreshQueryRAM
import FairDivision.Computation.Optimization.Convexity.NaturalSizeExpression
import Lax759944Proofs.Encoding
import Mathlib.Tactic

/-!
# Symbolic word bounds for the two actual recovery requests

Each expression is the corresponding already defined rational height
or classifier index bound. Their aggregate has polynomial binary size
by the shared adapter to the imported size inequalities. The chosen
RAM base therefore handles every guard of both fixed query producers.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryQueryExpressions

open FairDivision.Optimization.NaturalSizeExpression
open Lax759944.BinaryWordEncoding
open Lax109476Proofs.EncodingSize
open Lax109476Proofs.RationalSizeBounds
open Polynomial

abbrev Input := SourceColumnFreshQueryRAM.Input

def N : Expression := .dimension

def H : Expression := .height

def mass : Expression := .dotCap H

def maskTotal : Expression := .dotCap 1

def selectedTotal : Expression := .dotCap mass

def total : Expression := .maximum maskTotal selectedTotal

def deficit : Expression := 2 * total * total

def surplus : Expression := .dotCap (2 * mass)

def budgetOperand : Expression := .maximum surplus deficit

def extraOperand : Expression := .maximum H deficit

def capInput : Expression := .maximum H (H * deficit)

def priceCap : Expression := .dotCap capInput

def correctionOperand : Expression := .maximum surplus (2 * N + 1)

noncomputable def matrixSum : Expression := .power (2 * H) X

noncomputable def shortfall : Expression := 2 * matrixSum

noncomputable def selectedHeight : Expression := .power (2 * shortfall) X

noncomputable def rawPriceSum : Expression := .power (2 * (H * H)) X

noncomputable def mathematicalPriceCap : Expression := 2 * rawPriceSum * (H * selectedHeight)

noncomputable def mathematicalBudget : Expression := 2 * selectedHeight * selectedHeight

noncomputable def columnHeight : Expression :=
  .maximum (.maximum H H) (.maximum mathematicalPriceCap mathematicalBudget) + 1

def correctionHeight : Expression := .maximum H (correctionOperand * correctionOperand) + 1

def columnRows : Expression := (N * 2 + (N * N) * 2) + (N * 2 + 1)

def columnVars : Expression := N * N + N

def columnEntries : Expression := columnRows * columnVars + columnRows + columnVars

def correctionRows : Expression := N * 4 + ((N * N) * 3 + 1)

def correctionVars : Expression := N * N + N * N

def correctionEntries : Expression :=
  correctionRows * correctionVars + correctionRows + correctionVars

def squareGuard (e : Expression) : Expression := 2 * e * e + 3

def dimensions : Expression := N + N + N * N + 1

noncomputable def columnIndex : Expression := .power (columnEntries + N * N + N + 16) (C 2)

noncomputable def correctionIndex : Expression := .power (correctionEntries + N * N + N + 12) (C 2)

/-- One aggregate contains every arithmetic guard and all literal counts. -/
noncomputable def requirements : Expression :=
  dimensions + columnIndex + correctionIndex +
  squareGuard mass + squareGuard selectedTotal + squareGuard maskTotal + squareGuard total +
  squareGuard surplus + squareGuard budgetOperand + squareGuard extraOperand +
  squareGuard priceCap + squareGuard correctionOperand +
  columnHeight + correctionHeight + columnEntries + correctionEntries + H + 10

def readHeight (L : ℕ) : ℕ := 2 ^ (L + 3)

noncomputable def exponentPolynomial : Polynomial ℕ := requirements.width + X + 100

noncomputable def base (a : Input) : ℕ :=
  2 ^ exponentPolynomial.eval (bitSize (SourceColumnFreshQueryRAM.words a))

/-- The mathematical height formula's selected-column count is at most
n; replacing it with n gives the symbolic upper bound used for the writer. -/
theorem column_height_le {n h : ℕ} (q : Fin n → ℚ) (hh : 1 ≤ h) :
    SourceColumnLP.queryHeight h h (SourceColumnLP.priceCapHeight q h h h)
      (SourceColumnLP.budgetHeight q h) ≤ columnHeight.eval n h := by
  have hCard : SourceColumnLP.selectedCount q ≤ n := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hBase : 1 ≤ 2 * SourceColumnLP.shortfallHeight n h := by
    have hPow : 0 < (2 * h) ^ n := pow_pos (by omega) _
    dsimp [SourceColumnLP.shortfallHeight, SourceColumnLP.matrixSumHeight]
    omega
  have hSelected : SourceColumnLP.selectedHeight q h ≤ selectedHeight.eval n h := by
    simpa only [SourceColumnLP.selectedHeight, selectedHeight, shortfall, matrixSum,
      H, Expression.eval, SourceColumnLP.shortfallHeight, SourceColumnLP.matrixSumHeight,
      eval_X] using Nat.pow_le_pow_right hBase hCard
  dsimp [SourceColumnLP.queryHeight, SourceColumnLP.priceCapHeight,
    SourceColumnLP.priceSumHeight, SourceColumnLP.budgetHeight, SourceColumnLP.surplusSumHeight,
    SourceColumnLP.shortfallHeight, SourceColumnLP.matrixSumHeight,
    columnHeight, mathematicalPriceCap, mathematicalBudget, rawPriceSum,
    selectedHeight, shortfall, matrixSum, H, Expression.eval]
  simp only [eval_X]
  gcongr <;>
    simpa only [selectedHeight, shortfall, matrixSum, H, Expression.eval, eval_X] using hSelected

theorem parameters (a : Input) :
    a.1.market.1.agents ≤ bitSize (SourceColumnFreshQueryRAM.words a) ∧
    (SourceColumnFreshQueryRAM.words a).length ≤ bitSize (SourceColumnFreshQueryRAM.words a) := by
  have h := CommonLPFreshQueryResources.parameters a.1.market.1
  have hPart : bitSize (RationalMarketInputRAM.words a.1.market.1) ≤
      bitSize (SourceColumnFreshQueryRAM.words a) := by
    simp only [SourceColumnFreshQueryRAM.words, CommonPriceInputRAM.words, bitSize_append]
    omega
  exact ⟨h.1.trans hPart, Lax759944Proofs.Encoding.length_le_bitSize _⟩

set_option maxHeartbeats 700000 in
/-- Every numerical guard of both source query programs is now derived
from literal input length and the actual height formulas. -/
theorem numeric (a : Input) :
    let n := a.1.market.1.agents
    let h := readHeight (bitSize (SourceColumnFreshQueryRAM.words a))
    let B := base a
    1 ≤ h ∧ h < B ∧ (SourceColumnFreshQueryRAM.words a).length < B ∧
    (∀ u ∈ SourceColumnFreshQueryRAM.words a, u ≤ h) ∧
    SourceColumnDerivedDataRAM.WordBounds n h B ∧
    SourceColumnLP.ColumnClassifierWidth n B ∧
    SourceColumnLP.queryHeight h h (SourceColumnLP.priceCapHeight a.1.alpha h h h)
      (SourceColumnLP.budgetHeight a.1.alpha h) < B ∧
    SourceColumnLP.entryCount n < B ∧
    RecoveryCorrectionBudgetRAM.WordBounds n h B ∧
    SupportCorrectionLP.CorrectionClassifierWidth n B ∧
    SupportCorrectionLP.queryHeight h
      (RecoveryCorrectionBudgetRAM.operandHeight n h * RecoveryCorrectionBudgetRAM.operandHeight n h) < B ∧
    SupportCorrectionLP.entryCount n < B := by
  dsimp
  let n := a.1.market.1.agents
  let L := bitSize (SourceColumnFreshQueryRAM.words a)
  let h := readHeight L
  have hn : n ≤ L := (parameters a).1
  have hLength : (SourceColumnFreshQueryRAM.words a).length ≤ L := (parameters a).2
  have hh : 1 ≤ h := Nat.one_le_pow (L + 3) 2 (by decide)
  have hhSize : Nat.size h ≤ L + 4 := by simp [h, readHeight, Nat.size_pow]
  have small (e : Expression) (he : e.eval n h ≤ requirements.eval n h) :
      e.eval n h < base a := by
    change e.eval n h < 2 ^ exponentPolynomial.eval L
    have hBits := Expression.lt_pow_of_le e requirements n h L hn hhSize he
    exact hBits.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [exponentPolynomial, eval_add, eval_X, eval_ofNat]
      omega))
  have hDimensions := small dimensions (by simp only [requirements, Expression.eval]; omega)
  have hColumnIndex := small columnIndex (by simp only [requirements, Expression.eval]; omega)
  have hCorrectionIndex := small correctionIndex (by simp only [requirements, Expression.eval]; omega)
  have hMass := small (squareGuard mass) (by simp only [requirements, Expression.eval]; omega)
  have hSelected := small (squareGuard selectedTotal) (by simp only [requirements, Expression.eval]; omega)
  have hMask := small (squareGuard maskTotal) (by simp only [requirements, Expression.eval]; omega)
  have hTotal := small (squareGuard total) (by simp only [requirements, Expression.eval]; omega)
  have hSurplus := small (squareGuard surplus) (by simp only [requirements, Expression.eval]; omega)
  have hBudget := small (squareGuard budgetOperand) (by simp only [requirements, Expression.eval]; omega)
  have hExtra := small (squareGuard extraOperand) (by simp only [requirements, Expression.eval]; omega)
  have hCap := small (squareGuard priceCap) (by simp only [requirements, Expression.eval]; omega)
  have hCorrection := small (squareGuard correctionOperand) (by simp only [requirements, Expression.eval]; omega)
  have hColumnHeight := small columnHeight (by simp only [requirements, Expression.eval]; omega)
  have hCorrectionHeight := small correctionHeight (by simp only [requirements, Expression.eval]; omega)
  have hColumnCount := small columnEntries (by simp only [requirements, Expression.eval]; omega)
  have hCorrectionCount := small correctionEntries (by simp only [requirements, Expression.eval]; omega)
  have hHeight := small H (by simp only [requirements, Expression.eval]; omega)
  have hWord : ∀ u ∈ SourceColumnFreshQueryRAM.words a, u ≤ h := by
    intro u hu
    exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hTape : (SourceColumnFreshQueryRAM.words a).length < base a := by
    change (SourceColumnFreshQueryRAM.words a).length < 2 ^ exponentPolynomial.eval L
    exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide)
      ((size_le_self _).trans (by
        simp only [exponentPolynomial, eval_add, eval_X, eval_ofNat]
        omega)))
  have hDeficit : RecoverySelectedDeficitRAM.WordBounds n h (base a) := by
    refine ⟨hDimensions, ?_, ?_, ?_, ?_⟩
    · simpa only [squareGuard, mass, H, Expression.eval, pow_two, Nat.mul_assoc] using hMass
    · simpa only [squareGuard, selectedTotal, mass, H, Expression.eval, pow_two, Nat.mul_assoc]
        using hSelected
    · simpa only [squareGuard, maskTotal, Expression.eval, pow_two, Nat.mul_assoc] using hMask
    · simpa only [squareGuard, total, maskTotal, selectedTotal, mass, H, Expression.eval,
        RecoverySelectedDeficitRAM.totalHeight, pow_two, Nat.mul_assoc] using hTotal
  have hSurplusWidth : RecoverySurplusTotalRAM.WordBounds n h (base a) := by
    refine ⟨hDimensions, hDeficit.matrix, ?_⟩
    simpa only [squareGuard, surplus, mass, H, Expression.eval, pow_two, Nat.mul_assoc] using hSurplus
  have hColumnWidth : SourceColumnDerivedDataRAM.WordBounds n h (base a) := by
    refine ⟨⟨hDeficit, hSurplusWidth, ?_⟩, ?_, ?_⟩
    · simpa only [squareGuard, budgetOperand, surplus, deficit, total, maskTotal,
        selectedTotal, mass, H, Expression.eval, RecoveryBudgetHeight.budgetOperandHeight,
        RecoveryBudgetHeight.surplusHeight, RecoveryBudgetHeight.deficitHeight,
        RecoverySelectedDeficitRAM.totalHeight, pow_two, Nat.mul_assoc] using hBudget
    · simpa only [squareGuard, extraOperand, deficit, total, maskTotal, selectedTotal, mass, H,
        Expression.eval, SourceColumnDerivedDataRAM.extraOperandHeight,
        RecoveryBudgetHeight.deficitHeight, RecoverySelectedDeficitRAM.totalHeight, pow_two,
        Nat.mul_assoc] using hExtra
    · simpa only [squareGuard, priceCap, capInput, deficit, total, maskTotal, selectedTotal, mass, H,
        Expression.eval, SourceColumnDerivedDataRAM.capInputHeight,
        RecoveryBudgetHeight.deficitHeight, RecoverySelectedDeficitRAM.totalHeight, pow_two,
        Nat.mul_assoc] using hCap
  have hCorrectionWidth : RecoveryCorrectionBudgetRAM.WordBounds n h (base a) := by
    refine ⟨hSurplusWidth, ?_⟩
    simpa [squareGuard, correctionOperand, surplus, mass, H, N, Expression.eval,
      pow_two, Nat.mul_assoc, RecoveryCorrectionBudgetRAM.operandHeight, RecoveryBudgetHeight.surplusHeight] using hCorrection
  refine ⟨hh, hHeight, hTape, hWord, hColumnWidth, ⟨a.1.market.2, ?_⟩,
    (column_height_le a.1.alpha hh).trans_lt hColumnHeight, ?_, hCorrectionWidth,
    ⟨a.1.market.2, ?_⟩, ?_, ?_⟩
  · simpa [columnIndex, columnEntries, columnRows, columnVars, N, Expression.eval,
      SourceColumnLP.entryCount, SourceColumnLP.row_card, SourceColumnLP.var_card] using hColumnIndex
  · simpa [columnEntries, columnRows, columnVars, N, Expression.eval,
      SourceColumnLP.entryCount, SourceColumnLP.row_card, SourceColumnLP.var_card] using hColumnCount
  · simpa [correctionIndex, correctionEntries, correctionRows, correctionVars, N, Expression.eval,
      SupportCorrectionLP.entryCount, SupportCorrectionLP.row_card, SupportCorrectionLP.var_card] using hCorrectionIndex
  · simpa [correctionHeight, correctionOperand, surplus, mass, H, N, Expression.eval,
      SupportCorrectionLP.queryHeight, RecoveryCorrectionBudgetRAM.operandHeight,
      RecoveryBudgetHeight.surplusHeight] using hCorrectionHeight
  · simpa [correctionEntries, correctionRows, correctionVars, N, Expression.eval,
      SupportCorrectionLP.entryCount, SupportCorrectionLP.row_card, SupportCorrectionLP.var_card] using hCorrectionCount

end RecoveryQueryExpressions
end FairDivision.FE.Hardness
