import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedIntegerWordSize
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalReplicationScales
import ArithmeticPrograms.Rational.RationalTableReconstruction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Physical copied-market valuation words

The replicated search instance has `A` agents and `A·Q` labeled
items. A physical item is a pair of an original good and a copy
index. Its integer value is the integer value of its original good.
This file writes the whole rectangular table, rather than only its
`A × A` template, and bounds the length of the emitted binary word.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The integer value of one labeled copied good. -/
def expandedCopiedGoodsIntegerEntry
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) : ℤ :=
  expandedGoodsIntegerEntry (d := d) hT u i
    ((finProdFinEquiv.symm z).1)

/-- The integer utility of one labeled copied chore. The associated
nonnegative cost is its negation. -/
def expandedCopiedChoresIntegerEntry
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) : ℤ :=
  expandedChoresIntegerEntry (d := d) hT u i
    ((finProdFinEquiv.symm z).1)

/-- Framed row-major public binary word for the physical goods market. -/
def expandedCopiedGoodsIntegerWord
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalInstanceBits
    (fun i z =>
      (expandedCopiedGoodsIntegerEntry
        (k := k) (Q := Q) (d := d) hT u i z : ℚ))

/-- Framed row-major public binary word for the physical chores market. -/
def expandedCopiedChoresIntegerWord
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalInstanceBits
    (fun i z =>
      (expandedCopiedChoresIntegerEntry
        (k := k) (Q := Q) (d := d) hT u i z : ℚ))

/-- Each physical goods entry has exactly the real copied utility
specified by the mathematical hardness proof. -/
theorem expandedCopiedGoodsIntegerEntry_correct
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    (expandedCopiedGoodsIntegerEntry
      (d := d) hT u i z : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        goodsShift
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i
          ((finProdFinEquiv.symm z).1) := by
  exact expandedGoodsIntegerEntry_correct hT u hsource i
    ((finProdFinEquiv.symm z).1)

/-- The corresponding copied chore utility identity. -/
theorem expandedCopiedChoresIntegerEntry_correct
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    (expandedCopiedChoresIntegerEntry
      (d := d) hT u i z : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        choresUtility
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i
          ((finProdFinEquiv.symm z).1) := by
  exact expandedChoresIntegerEntry_correct hT u hsource i
    ((finProdFinEquiv.symm z).1)

/-- Every physical goods entry remains in the fixed integer alphabet. -/
theorem expandedCopiedGoodsIntegerEntry_bounds
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    -((4 * T : ℕ) : ℤ) ≤
        expandedCopiedGoodsIntegerEntry (d := d) hT u i z ∧
      expandedCopiedGoodsIntegerEntry (d := d) hT u i z ≤
        ((4 * T : ℕ) : ℤ) := by
  exact expandedGoodsIntegerEntry_bounds hT u i
    ((finProdFinEquiv.symm z).1)

/-- Every physical chore entry remains in the same alphabet. -/
theorem expandedCopiedChoresIntegerEntry_bounds
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    -((4 * T : ℕ) : ℤ) ≤
        expandedCopiedChoresIntegerEntry (d := d) hT u i z ∧
      expandedCopiedChoresIntegerEntry (d := d) hT u i z ≤
        ((4 * T : ℕ) : ℤ) := by
  exact expandedChoresIntegerEntry_bounds hT u i
    ((finProdFinEquiv.symm z).1)

/-- A rectangular fixed-alphabet table has a linear-per-entry binary
word bound, including both dimension headers. -/
theorem fixedAlphabetCopiedIntegerWord_length_le
    {A Q T : ℕ} (v : Fin A → Fin (A * Q) → ℤ)
    (hbound : ∀ i z,
      -((4 * T : ℕ) : ℤ) ≤ v i z ∧
        v i z ≤ ((4 * T : ℕ) : ℤ)) :
    (FairDivision.FE.rationalInstanceBits
      (fun i z => (v i z : ℚ))).length ≤
        2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
          A * (A * Q) * expandedIntegerEntryBudget T := by
  have hentry : ∀ i : Fin A, ∀ z : Fin (A * Q),
      FairDivision.FE.rationalEntryBitCost (v i z : ℚ) ≤
        expandedIntegerEntryBudget T := by
    intro i z
    have hmem : v i z ∈
        Finset.Icc (-((4 * T : ℕ) : ℤ)) ((4 * T : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr (hbound i z)
    exact Finset.le_sup (f := fun z : ℤ => FairDivision.FE.rationalEntryBitCost (z : ℚ)) hmem
  have hsum : FairDivision.FE.tableEntryCost
      FairDivision.FE.rationalEntryBitCost
        (fun i z => (v i z : ℚ)) ≤
        A * (A * Q) * expandedIntegerEntryBudget T := by
    unfold FairDivision.FE.tableEntryCost
    calc
      (∑ i : Fin A, ∑ z : Fin (A * Q),
        FairDivision.FE.rationalEntryBitCost (v i z : ℚ)) ≤
          ∑ i : Fin A, ∑ z : Fin (A * Q),
            expandedIntegerEntryBudget T := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro z _
              exact hentry i z
      _ = A * (A * Q) * expandedIntegerEntryBudget T := by
        simp
        ring
  have hlength := FairDivision.FE.rationalInstanceBits_length
    (fun i z => (v i z : ℚ))
  omega

/-- The actual copied goods instance has the rectangular word bound. -/
theorem expandedCopiedGoodsIntegerWord_length_le
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    (expandedCopiedGoodsIntegerWord
      (k := k) (Q := Q) (d := d) hT u).length ≤
      2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
        A * (A * Q) * expandedIntegerEntryBudget T := by
  exact fixedAlphabetCopiedIntegerWord_length_le
    (fun i z => expandedCopiedGoodsIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedGoodsIntegerEntry_bounds hT u i z)

/-- The actual copied chores instance has the same bound. -/
theorem expandedCopiedChoresIntegerWord_length_le
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    (expandedCopiedChoresIntegerWord
      (k := k) (Q := Q) (d := d) hT u).length ≤
      2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
        A * (A * Q) * expandedIntegerEntryBudget T := by
  exact fixedAlphabetCopiedIntegerWord_length_le
    (fun i z => expandedCopiedChoresIntegerEntry
      (k := k) (Q := Q) (d := d) hT u i z)
    (fun i z => expandedCopiedChoresIntegerEntry_bounds hT u i z)

/-- The exact physical goods word at the rational fixed scales. -/
def fixedExpandedCopiedGoodsWord
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    List Bool :=
  expandedCopiedGoodsIntegerWord
    (k := expandedPolynomialCopyCount
      (expandedRationalDimension ζ)
      (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n)
    (T := expandedRationalInterpolation ζ)
    (d := expandedRationalDimension ζ)
    (Q := expandedFixedReplicationCount ζ n)
    (expandedRationalInterpolation_pos ζ) u

/-- The exact physical chores word at the same fixed scales. -/
def fixedExpandedCopiedChoresWord
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    List Bool :=
  expandedCopiedChoresIntegerWord
    (k := expandedPolynomialCopyCount
      (expandedRationalDimension ζ)
      (expandedRationalInterpolation ζ)
      (expandedRationalCopyCoefficient ζ) n)
    (T := expandedRationalInterpolation ζ)
    (d := expandedRationalDimension ζ)
    (Q := expandedFixedReplicationCount ζ n)
    (expandedRationalInterpolation_pos ζ) u


/-- Uniform output-size bound for the fixed physical goods word. The
only instance-dependent factors are the explicit `A` and `Q`. -/
theorem fixedExpandedCopiedGoodsWord_length_le
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let T := expandedRationalInterpolation ζ
    (fixedExpandedCopiedGoodsWord ζ u).length ≤
      2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
        A * (A * Q) * expandedIntegerEntryBudget T := by
  exact expandedCopiedGoodsIntegerWord_length_le
    (Q := expandedFixedReplicationCount ζ n)
    (d := expandedRationalDimension ζ)
    (expandedRationalInterpolation_pos ζ) u

/-- Uniform output-size bound for the fixed physical chores word. -/
theorem fixedExpandedCopiedChoresWord_length_le
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let T := expandedRationalInterpolation ζ
    (fixedExpandedCopiedChoresWord ζ u).length ≤
      2 * Nat.size A + 2 * Nat.size (A * Q) + 2 +
        A * (A * Q) * expandedIntegerEntryBudget T := by
  exact expandedCopiedChoresIntegerWord_length_le
    (Q := expandedFixedReplicationCount ζ n)
    (d := expandedRationalDimension ζ)
    (expandedRationalInterpolation_pos ζ) u


/-- Parsing the exact fixed goods word returns the entire labeled-item
valuation table and preserves any following bitstream. -/
theorem decode_fixedExpandedCopiedGoodsWord_append
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ)
    (tail : List Bool) :
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let v : Fin A → Fin (A * Q) → ℚ :=
      fun i z => (expandedCopiedGoodsIntegerEntry
        (k := expandedPolynomialCopyCount
          (expandedRationalDimension ζ)
          (expandedRationalInterpolation ζ)
          (expandedRationalCopyCoefficient ζ) n)
        (T := expandedRationalInterpolation ζ)
        (d := expandedRationalDimension ζ)
        (Q := Q)
        (expandedRationalInterpolation_pos ζ) u i z : ℚ)
    FairDivision.FE.decodeRationalInstancePrefix
      (fixedExpandedCopiedGoodsWord ζ u ++ tail) =
        some ⟨A, A * Q, (v, tail)⟩ := by
  exact FairDivision.FE.decodeRationalInstancePrefix_append _ tail

/-- Parsing the exact fixed chores word returns its negative-utility
table with the same suffix guarantee. -/
theorem decode_fixedExpandedCopiedChoresWord_append
    (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ)
    (tail : List Bool) :
    let A := expandedFixedAgentCount ζ n
    let Q := expandedFixedReplicationCount ζ n
    let v : Fin A → Fin (A * Q) → ℚ :=
      fun i z => (expandedCopiedChoresIntegerEntry
        (k := expandedPolynomialCopyCount
          (expandedRationalDimension ζ)
          (expandedRationalInterpolation ζ)
          (expandedRationalCopyCoefficient ζ) n)
        (T := expandedRationalInterpolation ζ)
        (d := expandedRationalDimension ζ)
        (Q := Q)
        (expandedRationalInterpolation_pos ζ) u i z : ℚ)
    FairDivision.FE.decodeRationalInstancePrefix
      (fixedExpandedCopiedChoresWord ζ u ++ tail) =
        some ⟨A, A * Q, (v, tail)⟩ := by
  exact FairDivision.FE.decodeRationalInstancePrefix_append _ tail

/-- Every labeled item in a goods row has value `2T`, `2T+r`, or `4T`
for one row-specific `r ∈ [0,2T]`. -/
theorem expandedCopiedGoodsInteger_threeValues
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T)) :
    ∃ r : Fin (2 * T + 1),
      ∀ z : Fin (expandedAgentCount n k T * Q),
        expandedCopiedGoodsIntegerEntry (d := d) hT u i z =
            ((2 * T : ℕ) : ℤ) ∨
        expandedCopiedGoodsIntegerEntry (d := d) hT u i z =
            ((2 * T + r.val : ℕ) : ℤ) ∨
        expandedCopiedGoodsIntegerEntry (d := d) hT u i z =
            ((4 * T : ℕ) : ℤ) := by
  let r := expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)
  refine ⟨r, ?_⟩
  intro z
  unfold expandedCopiedGoodsIntegerEntry expandedGoodsIntegerEntry
  dsimp only
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- Physical goods values are positive integers between `2T` and `4T`. -/
theorem expandedCopiedGoodsInteger_positiveRange
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    ((2 * T : ℕ) : ℤ) ≤
        expandedCopiedGoodsIntegerEntry (d := d) hT u i z ∧
      expandedCopiedGoodsIntegerEntry (d := d) hT u i z ≤
        ((4 * T : ℕ) : ℤ) := by
  obtain ⟨r, hr⟩ :=
    expandedCopiedGoodsInteger_threeValues (d := d) (Q := Q)
      hT u i
  have hrupper : r.val ≤ 2 * T := Nat.le_of_lt_succ r.isLt
  rcases hr z with h | h | h <;>
    rw [h] <;> push_cast <;> omega


end FairDivision.FE.Hardness
