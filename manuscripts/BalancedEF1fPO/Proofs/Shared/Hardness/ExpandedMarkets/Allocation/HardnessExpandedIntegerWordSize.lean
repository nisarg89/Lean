import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedIntegerTable
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Tactic

/-!
# Fixed-alphabet output size of expanded integral FE instances

Every scaled goods or chores utility is an integer between `-4T` and
`4T`. For fixed interpolation length `T`, the binary entry cost is a
fixed constant. The copied market dimension is polynomial in the
source dimension, so the emitted square valuation word has a quadratic
size bound in that copied dimension.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One bit budget for the fixed integer alphabet of both reductions. -/
def expandedIntegerEntryBudget (T : ℕ) : ℕ :=
  (Finset.Icc (-((4 * T : ℕ) : ℤ)) ((4 * T : ℕ) : ℤ)).sup
    (fun z : ℤ => FairDivision.FE.rationalEntryBitCost (z : ℚ))

/-- The goods entry lies in the fixed alphabet interval. -/
theorem expandedGoodsIntegerEntry_bounds
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) :
    -((4 * T : ℕ) : ℤ) ≤
        expandedGoodsIntegerEntry (d := d) hT u i g ∧
      expandedGoodsIntegerEntry (d := d) hT u i g ≤
        ((4 * T : ℕ) : ℤ) := by
  unfold expandedGoodsIntegerEntry
  let r := expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)
  have hr : r.val ≤ 2 * T := Nat.le_of_lt_succ r.isLt
  dsimp only
  dsimp only [r] at hr
  split_ifs <;> push_cast <;> omega

/-- The negative chores entry lies in the same fixed alphabet interval. -/
theorem expandedChoresIntegerEntry_bounds
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (i g : Fin (expandedAgentCount n k T)) :
    -((4 * T : ℕ) : ℤ) ≤
        expandedChoresIntegerEntry (d := d) hT u i g ∧
      expandedChoresIntegerEntry (d := d) hT u i g ≤
        ((4 * T : ℕ) : ℤ) := by
  unfold expandedChoresIntegerEntry
  let r := expandedGridMiddleIndex hT
    ((expandedAgentCode n k T).symm i)
  have hr : r.val ≤ 2 * T := Nat.le_of_lt_succ r.isLt
  dsimp only
  dsimp only [r] at hr
  split_ifs <;> push_cast <;> omega

/-- A fixed-alphabet integer table has a quadratic framed bitstream
bound. -/
theorem fixedAlphabetIntegerWord_length_le
    {A T : ℕ} (v : Fin A → Fin A → ℤ)
    (hbound : ∀ i g,
      -((4 * T : ℕ) : ℤ) ≤ v i g ∧
        v i g ≤ ((4 * T : ℕ) : ℤ)) :
    (FairDivision.FE.rationalInstanceBits
      (fun i g => (v i g : ℚ))).length ≤
        4 * Nat.size A + 2 + A * A * expandedIntegerEntryBudget T := by
  have hentry : ∀ i g : Fin A,
      FairDivision.FE.rationalEntryBitCost (v i g : ℚ) ≤
        expandedIntegerEntryBudget T := by
    intro i g
    have hmem : v i g ∈
        Finset.Icc (-((4 * T : ℕ) : ℤ)) ((4 * T : ℕ) : ℤ) :=
      Finset.mem_Icc.mpr (hbound i g)
    exact Finset.le_sup (f := fun z : ℤ => FairDivision.FE.rationalEntryBitCost (z : ℚ)) hmem
  have hsum : FairDivision.FE.tableEntryCost
      FairDivision.FE.rationalEntryBitCost
        (fun i g => (v i g : ℚ)) ≤
        A * A * expandedIntegerEntryBudget T := by
    unfold FairDivision.FE.tableEntryCost
    calc
      (∑ i : Fin A, ∑ g : Fin A,
        FairDivision.FE.rationalEntryBitCost (v i g : ℚ)) ≤
          ∑ i : Fin A, ∑ g : Fin A,
            expandedIntegerEntryBudget T := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro g _
              exact hentry i g
      _ = A * A * expandedIntegerEntryBudget T := by simp; ring
  have hlength := FairDivision.FE.rationalInstanceBits_length
    (fun i g => (v i g : ℚ))
  omega

/-- The goods valuation word has the fixed-alphabet polynomial bound. -/
theorem expandedGoodsIntegerWord_length_le
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    (expandedGoodsIntegerWord (k := k) (d := d) hT u).length ≤
      4 * Nat.size A + 2 + A * A * expandedIntegerEntryBudget T := by
  exact fixedAlphabetIntegerWord_length_le
    (fun i g => expandedGoodsIntegerEntry (d := d) hT u i g)
    (fun i g => expandedGoodsIntegerEntry_bounds hT u i g)

/-- The negative chores valuation word has the same bound. -/
theorem expandedChoresIntegerWord_length_le
    {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ) :
    let A := expandedAgentCount n k T
    (expandedChoresIntegerWord (k := k) (d := d) hT u).length ≤
      4 * Nat.size A + 2 + A * A * expandedIntegerEntryBudget T := by
  exact fixedAlphabetIntegerWord_length_le
    (fun i g => expandedChoresIntegerEntry (d := d) hT u i g)
    (fun i g => expandedChoresIntegerEntry_bounds hT u i g)

end FairDivision.FE.Hardness
