import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Scales.HardnessExpandedCopiedIntegerWord
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Finite arithmetic behind the FE copied-market entry producer

One entry needs only its expanded rational level (`zero`, `middle`, or
`one`) and the row's integer interpolation index. The following exact
integer formulas let a fixed RAM program write the physical goods and
chores numerator arrays without computing arbitrary rational arithmetic.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The three-way category of a rational expanded-market value. The
middle category is the fallback; the common-grid theorem proves that
no fourth value occurs on the promised source input. -/
def expandedEntryCategory (q : ℚ) : ℕ :=
  if q = 0 then 0 else if q = 1 then 2 else 1

/-- Positive integer goods numerator from category and row index. -/
def expandedGoodsTagMagnitude (T tag r : ℕ) : ℕ :=
  if tag = 0 then 2 * T
  else if tag = 2 then 4 * T
  else 2 * T + r

/-- Magnitude of the negative integer chores numerator. -/
def expandedChoresTagMagnitude (T tag r : ℕ) : ℕ :=
  if tag = 0 then 4 * T
  else if tag = 2 then 2 * T
  else 4 * T - r

/-- The category always fits in two natural bits. -/
theorem expandedEntryCategory_le_two (q : ℚ) :
    expandedEntryCategory q ≤ 2 := by
  unfold expandedEntryCategory
  split_ifs <;> omega

/-- The two finite formulas are precisely the physical integer table
entries in the manuscript, for every rational `q`. -/
theorem expandedGoodsIntegerEntry_tagFormula
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) :
    expandedGoodsIntegerEntry (d := d) hT u i g =
      (expandedGoodsTagMagnitude T
        (expandedEntryCategory
          (expandedSquareValueRatExplicit (d := d) u i g))
        (expandedGridMiddleIndex hT
          ((expandedAgentCode n k T).symm i)).val : ℤ) := by
  unfold expandedGoodsIntegerEntry expandedGoodsTagMagnitude
    expandedEntryCategory
  dsimp only
  by_cases hz : expandedSquareValueRatExplicit (d := d) u i g = 0 <;>
    by_cases ho : expandedSquareValueRatExplicit (d := d) u i g = 1 <;> simp [hz, ho]

/-- The chore utility is the negative of the corresponding
category-and-row magnitude. -/
theorem expandedChoresIntegerEntry_tagFormula
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) :
    expandedChoresIntegerEntry (d := d) hT u i g =
      - (expandedChoresTagMagnitude T
        (expandedEntryCategory
          (expandedSquareValueRatExplicit (d := d) u i g))
        (expandedGridMiddleIndex hT
          ((expandedAgentCode n k T).symm i)).val : ℤ) := by
  have hr : (expandedGridMiddleIndex hT
      ((expandedAgentCode n k T).symm i)).val ≤ 2 * T := by
    have h := (expandedGridMiddleIndex hT
      ((expandedAgentCode n k T).symm i)).isLt
    omega
  unfold expandedChoresIntegerEntry expandedChoresTagMagnitude
    expandedEntryCategory
  dsimp only
  by_cases hz : expandedSquareValueRatExplicit (d := d) u i g = 0 <;>
    by_cases ho : expandedSquareValueRatExplicit (d := d) u i g = 1 <;> simp [hz, ho]
  rw [Int.ofNat_sub (by omega)]
  push_cast
  omega

/-- A row index from the explicit grid remains in the interpolation
range, including the endpoint values used in nonintermediate rows. -/
theorem expandedRowIndex_le_twoT
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin (expandedAgentCount n k T)) :
    (expandedGridMiddleIndex hT
      ((expandedAgentCode n k T).symm i)).val ≤ 2 * T := by
  have h := (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).isLt
  omega

/-- Both branch numerators are nonnegative and at most `4T`. -/
theorem expandedTagMagnitudes_le_fourT
    (T tag r : ℕ) (hr : r ≤ 2 * T) :
    expandedGoodsTagMagnitude T tag r ≤ 4 * T ∧
      expandedChoresTagMagnitude T tag r ≤ 4 * T := by
  unfold expandedGoodsTagMagnitude expandedChoresTagMagnitude
  split_ifs <;> omega

/-- With the paper's positive interpolation length, all shifted
goods and chore-cost entries are strictly positive. This makes the
canonical sign register constant in each branch. -/
theorem expandedTagMagnitudes_pos
    (T tag r : ℕ) (hT : 0 < T) (hr : r ≤ 2 * T) :
    0 < expandedGoodsTagMagnitude T tag r ∧
      0 < expandedChoresTagMagnitude T tag r := by
  unfold expandedGoodsTagMagnitude expandedChoresTagMagnitude
  split_ifs <;> omega

/-- The canonical rational fields of each signed integer entry can be
loaded from its category-and-row magnitude: goods have sign zero and
chores have sign one when their magnitude is positive. -/
theorem expandedGoodsTagMagnitude_canonicalFields
    (T tag r : ℕ) :
    ((expandedGoodsTagMagnitude T tag r : ℤ) : ℚ).num.natAbs =
        expandedGoodsTagMagnitude T tag r ∧
      ((expandedGoodsTagMagnitude T tag r : ℤ) : ℚ).den = 1 := by
  simp

/-- Negative chores have exactly the magnitude prescribed by the
category formula; zero is canonically nonnegative. -/
theorem expandedChoresTagMagnitude_canonicalFields
    (T tag r : ℕ) :
    ((-(expandedChoresTagMagnitude T tag r : ℤ)) : ℚ).num.natAbs =
        expandedChoresTagMagnitude T tag r ∧
      ((-(expandedChoresTagMagnitude T tag r : ℤ)) : ℚ).den = 1 := by
  simp

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- The three-way category of a physical copied item is its original
good's category. Copy labels affect only the item index, never a value. -/
def expandedCopiedEntryCategory
    {n k T d Q : ℕ} (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) : ℕ :=
  expandedEntryCategory
    (expandedSquareValueRatExplicit (d := d) u i
      ((finProdFinEquiv.symm z).1))

/-- The corresponding physical row index is shared by every item in
the row and can be computed once before scanning its copies. -/
def expandedCopiedRowIndex
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin (expandedAgentCount n k T)) : ℕ :=
  (expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)).val

theorem expandedCopiedRowIndex_le_twoT
    {n k T : ℕ} (hT : 0 < T)
    (i : Fin (expandedAgentCount n k T)) :
    expandedCopiedRowIndex hT i ≤ 2 * T :=
  expandedRowIndex_le_twoT hT i

/-- Exact physical integer goods value from the finite category and
one row-index register. -/
theorem expandedCopiedGoodsIntegerEntry_tagFormula
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    expandedCopiedGoodsIntegerEntry (Q := Q) (d := d) hT u i z =
      (expandedGoodsTagMagnitude T
        (expandedCopiedEntryCategory (d := d) u i z)
        (expandedCopiedRowIndex hT i) : ℤ) := by
  exact expandedGoodsIntegerEntry_tagFormula hT u i
    ((finProdFinEquiv.symm z).1)

/-- Exact physical negative chore utility from the same category and
row-index registers. -/
theorem expandedCopiedChoresIntegerEntry_tagFormula
    {n k T d Q : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i : Fin (expandedAgentCount n k T))
    (z : Fin (expandedAgentCount n k T * Q)) :
    expandedCopiedChoresIntegerEntry (Q := Q) (d := d) hT u i z =
      - (expandedChoresTagMagnitude T
        (expandedCopiedEntryCategory (d := d) u i z)
        (expandedCopiedRowIndex hT i) : ℤ) := by
  exact expandedChoresIntegerEntry_tagFormula hT u i
    ((finProdFinEquiv.symm z).1)

end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness

/-- Exact canonical sign, numerator, and denominator of a positive
shifted-goods entry, expressed only through its finite tag. -/
theorem expandedGoodsTag_canonicalTriple
    (T tag r : ℕ) :
    let q : ℚ := (expandedGoodsTagMagnitude T tag r : ℕ)
    Lax109476Proofs.RamRationalArrays.rationalSign q = 0 ∧
      q.num.natAbs = expandedGoodsTagMagnitude T tag r ∧
      q.den = 1 := by
  have nonneg := Int.ofNat_nonneg (expandedGoodsTagMagnitude T tag r)
  simp [Lax109476Proofs.RamRationalArrays.rationalSign, not_lt_of_ge nonneg]

/-- Exact canonical fields of a negative chore entry. The positive
interpolation length excludes the zero-sign exception. -/
theorem expandedChoresTag_canonicalTriple
    (T tag r : ℕ) (hT : 0 < T) (hr : r ≤ 2 * T) :
    let q : ℚ := -(expandedChoresTagMagnitude T tag r : ℕ)
    Lax109476Proofs.RamRationalArrays.rationalSign q = 1 ∧
      q.num.natAbs = expandedChoresTagMagnitude T tag r ∧
      q.den = 1 := by
  have hpos := (expandedTagMagnitudes_pos T tag r hT hr).2
  simp [Lax109476Proofs.RamRationalArrays.rationalSign, Nat.ne_of_gt hpos]

end FairDivision.FE.Hardness
