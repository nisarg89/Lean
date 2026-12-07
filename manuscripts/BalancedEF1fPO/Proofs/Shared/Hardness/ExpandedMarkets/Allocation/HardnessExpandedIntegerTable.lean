import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalGrid
import FairDivision.Markets.HyllandZeckhauser.Support.HardnessShiftFairness
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Tactic

/-!
# Explicit integer tables for the expanded FE goods and chores instances

The paper multiplies its three-level rational rows by `2T` after a
uniform shift. These definitions perform the multiplication through the
fixed-grid numerator, so the instance writer emits bounded integers
rather than first constructing arbitrary real numbers.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Integer shifted-goods value at one square-table entry. -/
def expandedGoodsIntegerEntry
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) : ℤ :=
  let q := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u i g
  let r := (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).val
  if q = 0 then (2 * T : ℕ)
  else if q = 1 then (4 * T : ℕ)
  else ((2 * T + r : ℕ) : ℤ)

/-- Integer negative chore utility at one square-table entry. -/
def expandedChoresIntegerEntry
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) : ℤ :=
  let q := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u i g
  let r := (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).val
  if q = 0 then -((4 * T : ℕ) : ℤ)
  else if q = 1 then -((2 * T : ℕ) : ℤ)
  else (r : ℤ) - (4 * T : ℕ)

/-- The nonnegative chore cost encoded for copied fairness checks. -/
def expandedChoresCostIntegerEntry
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) : ℤ :=
  - expandedChoresIntegerEntry (d := d) hT u i g

private theorem scaled_grid_middle_goods
    {T r : ℕ} (hT : 0 < T) :
    ((2 * T : ℕ) : ℚ) *
      (((r : ℚ) / (2 * T : ℕ)) + 1) =
        ((2 * T + r : ℕ) : ℚ) := by
  have hden : ((2 * T : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * T ≠ 0)
  field_simp [hden]
  <;> push_cast
  <;> ring

private theorem scaled_grid_middle_chores
    {T r : ℕ} (hT : 0 < T) :
    ((2 * T : ℕ) : ℚ) *
      (((r : ℚ) / (2 * T : ℕ)) - 2) =
        (r : ℚ) - (4 * T : ℕ) := by
  have hden : ((2 * T : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * T ≠ 0)
  field_simp [hden]
  <;> push_cast
  <;> ring

/-- The explicit integer entry is exactly the real scaled-goods value. -/
theorem expandedGoodsIntegerEntry_correct
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    (expandedGoodsIntegerEntry (d := d) hT u i g : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        goodsShift
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i g := by
  let q := expandedSquareValueRatExplicit (d := d) u i g
  let r := (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).val
  have hrow := expandedValueRat_commonGrid hT u hsource
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)
  change q = 0 ∨ q = (r : ℚ) / (2 * T : ℕ) ∨ q = 1
    at hrow
  have hcast := expandedSquareValueRatExplicit_cast
    (d := d) u i g
  change (q : ℝ) = expandedSquareValueExplicit (d := d)
    (fun a b => (u a b : ℝ)) i g at hcast
  rcases hrow with hzero | hmiddle | hone
  · simp [expandedGoodsIntegerEntry, q, hzero,
      goodsShift, ← hcast, hzero]
  · by_cases hq0 : q = 0
    · simp [expandedGoodsIntegerEntry, q, hq0,
        goodsShift, ← hcast, hq0]
    by_cases hq1 : q = 1
    · simp [expandedGoodsIntegerEntry, q, hq1,
        goodsShift, ← hcast, hq1]
      <;> ring
    have hrat := scaled_grid_middle_goods (T := T) (r := r) hT
    rw [← hmiddle] at hrat
    have hreal :
        ((2 * T : ℕ) : ℝ) * ((q : ℝ) + 1) =
          ((2 * T + r : ℕ) : ℝ) := by exact_mod_cast hrat
    simp only [expandedGoodsIntegerEntry, q, r,
      if_neg hq0, if_neg hq1, goodsShift]
    rw [← hcast]
    exact hreal.symm
  · simp [expandedGoodsIntegerEntry, q, hone,
      goodsShift, ← hcast, hone]
    <;> ring

/-- The explicit integer entry is exactly the real scaled negative
chore utility; its negation is the scaled nonnegative cost. -/
theorem expandedChoresIntegerEntry_correct
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    (expandedChoresIntegerEntry (d := d) hT u i g : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        choresUtility
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i g := by
  let q := expandedSquareValueRatExplicit (d := d) u i g
  let r := (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).val
  have hrow := expandedValueRat_commonGrid hT u hsource
    ((expandedAgentCode n k T).symm i)
    ((expandedGoodCode n k T d).symm g)
  change q = 0 ∨ q = (r : ℚ) / (2 * T : ℕ) ∨ q = 1
    at hrow
  have hcast := expandedSquareValueRatExplicit_cast
    (d := d) u i g
  change (q : ℝ) = expandedSquareValueExplicit (d := d)
    (fun a b => (u a b : ℝ)) i g at hcast
  rcases hrow with hzero | hmiddle | hone
  · simp [expandedChoresIntegerEntry, q, hzero,
      choresUtility, ← hcast, hzero]
    <;> ring
  · by_cases hq0 : q = 0
    · simp [expandedChoresIntegerEntry, q, hq0,
        choresUtility, ← hcast, hq0]
      <;> ring
    by_cases hq1 : q = 1
    · simp [expandedChoresIntegerEntry, q, hq1,
        choresUtility, ← hcast, hq1]
      <;> ring
    have hrat := scaled_grid_middle_chores (T := T) (r := r) hT
    rw [← hmiddle] at hrat
    have hreal :
        ((2 * T : ℕ) : ℝ) * ((q : ℝ) - 2) =
          (r : ℝ) - (4 * T : ℕ) := by exact_mod_cast hrat
    simp only [expandedChoresIntegerEntry, q, r,
      if_neg hq0, if_neg hq1, choresUtility]
    rw [← hcast]
    simpa only [Int.cast_sub, Int.cast_natCast, r] using hreal.symm
  · simp [expandedChoresIntegerEntry, q, hone,
      choresUtility, ← hcast, hone]
    <;> ring

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The row-major binary instance presented to the copied-goods search
problem. Its values are bounded integers represented as rationals. -/
def expandedGoodsIntegerWord
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalInstanceBits
    (fun i g => (expandedGoodsIntegerEntry (k := k) (d := d) hT u i g : ℚ))

/-- The row-major binary instance presented to the copied-chores search
problem, using negative utilities. -/
def expandedChoresIntegerWord
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalInstanceBits
    (fun i g => (expandedChoresIntegerEntry (k := k) (d := d) hT u i g : ℚ))

/-- The accompanying nonnegative chore-cost table for the fairness
certificate; each entry is the negative of the utility entry. -/
def expandedChoresCostIntegerWord
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) : List Bool :=
  FairDivision.FE.rationalInstanceBits
    (fun i g => (expandedChoresCostIntegerEntry (k := k) (d := d) hT u i g : ℚ))

/-- Entrywise correspondence between the emitted integer goods word
and the real-valued table in the mathematical transfer theorem. -/
theorem expandedGoodsIntegerWord_entry_correct
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    (((expandedGoodsIntegerEntry (d := d) hT u i g : ℤ) : ℚ) : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        goodsShift
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i g := by
  exact expandedGoodsIntegerEntry_correct hT u hsource i g

/-- Entrywise correspondence for the emitted negative chores table. -/
theorem expandedChoresIntegerWord_entry_correct
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hsource : ∀ i g,
      u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    (((expandedChoresIntegerEntry (d := d) hT u i g : ℤ) : ℚ) : ℝ) =
      ((2 * T : ℕ) : ℝ) *
        choresUtility
          (expandedSquareValueExplicit (d := d)
            (fun a b => (u a b : ℝ))) i g := by
  exact expandedChoresIntegerEntry_correct hT u hsource i g

end FairDivision.FE.Hardness
