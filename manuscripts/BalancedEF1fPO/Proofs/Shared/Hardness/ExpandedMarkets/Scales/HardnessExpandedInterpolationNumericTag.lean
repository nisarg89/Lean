import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedFiniteCategory
import Mathlib.Tactic

/-!
# Numeric intermediate-row category tags

The first interpolation stage reaches the exact value one at its final
row. Every other positive interpolation level is strictly between zero
and one. This replaces the row's rational equality test by a fixed
integer comparison in the physical copied-market producer.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- One intermediate level has category two only at the last row of the
first stage. All other intermediate levels have category one. -/
def expandedInterpolationNumericLevelTag
    (T : ℕ) (t : Fin (2 * T - 1)) : ℕ :=
  if t.val + 1 = T then 2 else 1

/-- The quotient in the first stage is positive. -/
theorem interpolationLevelRat_first_pos
    (T : ℕ) (hT : 0 < T)
    (t : Fin (2 * T - 1)) (hphase : t.val < T) :
    0 < interpolationLevelRat T t := by
  have hden : (0 : ℚ) < T := by exact_mod_cast hT
  have hnum : (0 : ℚ) < (t.val + 1 : ℕ) := by
    exact_mod_cast Nat.succ_pos t.val
  simpa [interpolationLevelRat, hphase] using
    (div_pos hnum hden)

/-- The quotient in the second stage is positive and below one. -/
theorem interpolationLevelRat_second_mem_Ioo
    (T : ℕ) (hT : 0 < T)
    (t : Fin (2 * T - 1)) (hphase : ¬ t.val < T) :
    0 < interpolationLevelRat T t ∧
      interpolationLevelRat T t < 1 := by
  have hnumNat : 0 < t.val + 1 - T := by omega
  have hltNat : t.val + 1 - T < 2 * T := by
    have ht := t.isLt
    omega
  have hden : (0 : ℚ) < 2 * (T : ℚ) := by
    exact_mod_cast (by omega : 0 < 2 * T)
  have hnum : (0 : ℚ) < (t.val + 1 - T : ℕ) := by
    exact_mod_cast hnumNat
  have hlt : ((t.val + 1 - T : ℕ) : ℚ) <
      2 * (T : ℚ) := by
    exact_mod_cast hltNat
  constructor
  · simpa [interpolationLevelRat, hphase] using
      (div_pos hnum hden)
  · have hq : ((t.val + 1 - T : ℕ) : ℚ) /
        (2 * (T : ℚ)) < 1 :=
      (div_lt_iff₀ hden).2 (by simpa using hlt)
    simpa [interpolationLevelRat, hphase] using hq

/-- In the first stage the quotient equals one exactly at the endpoint. -/
theorem interpolationLevelRat_first_eq_one_iff
    (T : ℕ) (hT : 0 < T)
    (t : Fin (2 * T - 1)) (hphase : t.val < T) :
    interpolationLevelRat T t = 1 ↔ t.val + 1 = T := by
  have hden : (T : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hT)
  constructor
  · intro h
    have hq : ((t.val + 1 : ℕ) : ℚ) / (T : ℚ) = 1 := by
      simpa [interpolationLevelRat, hphase] using h
    have hcast : ((t.val + 1 : ℕ) : ℚ) = (T : ℚ) := by
      apply (div_eq_one_iff_eq hden).mp
      exact hq
    exact_mod_cast hcast
  · intro hend
    simp [interpolationLevelRat, hphase, hend,
      hden]

/-- A rational comparison in the abstract table is exactly the integer
endpoint test used by the physical writer. -/
theorem expandedInterpolationLevelCategory_eq_numeric
    (T : ℕ) (hT : 0 < T)
    (t : Fin (2 * T - 1)) :
    expandedInterpolationLevelCategory T t =
      expandedInterpolationNumericLevelTag T t := by
  by_cases hphase : t.val < T
  · by_cases hend : t.val + 1 = T
    · have hq := (interpolationLevelRat_first_eq_one_iff
        T hT t hphase).2 hend
      simp [expandedInterpolationLevelCategory,
        expandedInterpolationNumericLevelTag,
        expandedEntryCategory, hend, hq]
    · have hpos := interpolationLevelRat_first_pos
        T hT t hphase
      have hnotOne : interpolationLevelRat T t ≠ 1 := by
        intro hq
        exact hend ((interpolationLevelRat_first_eq_one_iff
          T hT t hphase).mp hq)
      simp [expandedInterpolationLevelCategory,
        expandedInterpolationNumericLevelTag,
        expandedEntryCategory, hend, ne_of_gt hpos,
        hnotOne]
  · have hpos := (interpolationLevelRat_second_mem_Ioo
        T hT t hphase).1
    have hlt := (interpolationLevelRat_second_mem_Ioo
        T hT t hphase).2
    have hend : t.val + 1 ≠ T := by omega
    have hnotOne : interpolationLevelRat T t ≠ 1 :=
      ne_of_lt hlt
    simp [expandedInterpolationLevelCategory,
      expandedInterpolationNumericLevelTag,
      expandedEntryCategory, hend, ne_of_gt hpos,
      hnotOne]

/-- A finite formula for the full interpolation category, using only
source tag and integer row comparisons. -/
def expandedInterpolationNumericCategory
    (T : ℕ) (t : Fin (2 * T - 1)) (sourceTag : ℕ) : ℕ :=
  if t.val < T then
    if sourceTag = 2 then expandedInterpolationNumericLevelTag T t
    else 0
  else if sourceTag = 2 then 2
  else if sourceTag = 1 then expandedInterpolationNumericLevelTag T t
  else 0

theorem expandedInterpolationCategory_eq_numeric
    (T : ℕ) (hT : 0 < T)
    (t : Fin (2 * T - 1)) (sourceTag : ℕ) :
    expandedInterpolationCategory T t sourceTag =
      expandedInterpolationNumericCategory T t sourceTag := by
  unfold expandedInterpolationCategory
    expandedInterpolationNumericCategory
  split_ifs <;> try rfl
  all_goals exact expandedInterpolationLevelCategory_eq_numeric T hT t

end FairDivision.FE.Hardness
