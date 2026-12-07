import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLiteralCoefficientRAM
import Mathlib.Tactic

/-!
# Numeric classification of the flat Pareto LP stream

Codes 0--5 are the six literal rational cases, and code 6 reads the
valuation/candidate/total bank at `bankIndex` with the indicated sign.
This is the pure reference function for a fixed RAM decision tree. Its
input is one flat row-major index; neither the dimensions nor the
number of matrix rows is built into the machine program.

-/

set_option autoImplicit false

namespace FairDivision.FE

structure RationalParetoNumericCode where
  kind : ℕ
  bankIndex : ℕ
  negative : ℕ
  deriving DecidableEq

def rationalParetoNumericLiteral (kind : ℕ) :
    RationalParetoNumericCode :=
  ⟨kind, 0, 0⟩

def rationalParetoNumericBank (index negative : ℕ) :
    RationalParetoNumericCode :=
  ⟨6, index, negative⟩

/-- Row blocks: two per item, two per agent quota, one per individual
utility, one total-gain row, then one unit-box row per variable. -/
def rationalParetoMatrixNumericCode (n m row col : ℕ) :
    RationalParetoNumericCode :=
  if row < 2 * m then
    if col < n * m ∧ col % m = row / 2 then
      rationalParetoNumericLiteral
        (if row % 2 = 1 then 1 else 2)
    else rationalParetoNumericLiteral 0
  else if row < 2 * m + 2 * n then
    if col < n * m ∧ col / m = (row - 2 * m) / 2 then
      rationalParetoNumericLiteral
        (if (row - 2 * m) % 2 = 1 then 1 else 2)
    else rationalParetoNumericLiteral 0
  else if row < 2 * m + 2 * n + n then
    if col < n * m ∧ col / m = row - (2 * m + 2 * n) then
      rationalParetoNumericBank col 1
    else rationalParetoNumericLiteral 0
  else if row = 2 * m + 2 * n + n then
    if col < n * m then rationalParetoNumericBank col 1
    else if col = n * m then rationalParetoNumericLiteral 1
    else rationalParetoNumericLiteral 0
  else if col = row - (2 * m + 2 * n + n + 1) then
    rationalParetoNumericLiteral 1
  else rationalParetoNumericLiteral 0

/-- RHS blocks follow the same row encoding, including upper-box rows. -/
def rationalParetoRhsNumericCode (n m row : ℕ) :
    RationalParetoNumericCode :=
  if row < 2 * m then
    rationalParetoNumericLiteral
      (if row % 2 = 1 then 1 else 2)
  else if row < 2 * m + 2 * n then
    rationalParetoNumericLiteral
      (if (row - 2 * m) % 2 = 1 then 5 else 4)
  else if row < 2 * m + 2 * n + n then
    rationalParetoNumericBank
      (n * m + row - (2 * m + 2 * n)) 1
  else if row = 2 * m + 2 * n + n then
    rationalParetoNumericBank (n * m + n) 1
  else rationalParetoNumericLiteral 1

def rationalParetoCostNumericCode (n m col : ℕ) :
    RationalParetoNumericCode :=
  rationalParetoNumericLiteral (if col = n * m then 1 else 0)

/-- One flat index chooses matrix, RHS, or objective by two segment
tests, then chooses one of seven coefficient cases. -/
def rationalParetoFlatNumericCode (n m k : ℕ) :
    RationalParetoNumericCode :=
  let R := rationalParetoLaxRows n m
  let S := rationalParetoLaxColumns n m
  if k < R * S then
    rationalParetoMatrixNumericCode n m (k / S) (k % S)
  else if k < R * S + R then
    rationalParetoRhsNumericCode n m (k - R * S)
  else rationalParetoCostNumericCode n m (k - (R * S + R))

theorem rationalParetoMatrixNumericCode_kind_le
    (n m row col : ℕ) :
    (rationalParetoMatrixNumericCode n m row col).kind ≤ 6 := by
  unfold rationalParetoMatrixNumericCode
    rationalParetoNumericLiteral rationalParetoNumericBank
  split_ifs <;> simp_all <;> omega

theorem rationalParetoRhsNumericCode_kind_le
    (n m row : ℕ) :
    (rationalParetoRhsNumericCode n m row).kind ≤ 6 := by
  unfold rationalParetoRhsNumericCode
    rationalParetoNumericLiteral rationalParetoNumericBank
  split_ifs <;> simp_all <;> omega

theorem rationalParetoFlatNumericCode_kind_le
    (n m k : ℕ) :
    (rationalParetoFlatNumericCode n m k).kind ≤ 6 := by
  dsimp only [rationalParetoFlatNumericCode]
  split_ifs
  · exact rationalParetoMatrixNumericCode_kind_le ..
  · exact rationalParetoRhsNumericCode_kind_le ..
  · dsimp only [rationalParetoCostNumericCode,
      rationalParetoNumericLiteral]
    split_ifs <;> decide

end FairDivision.FE
