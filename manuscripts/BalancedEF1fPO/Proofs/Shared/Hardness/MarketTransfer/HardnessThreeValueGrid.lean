import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedTransfer

/-!
# Fixed integer value alphabet in the Section 4 hardness reduction

The source market has three values `0`, `rᵢ`, and `1`, with each middle
value on the fixed grid of denominator `2T`. Multiplying the shifted goods
or chores values by the fixed positive integer `C = 2T` yields integers
from a fixed finite alphabet independent of the market size.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Three-valued source utilities on a fixed rational grid. -/
def ThreeValueGrid {A : ℕ} (T : ℕ)
    (w : Fin A → Fin A → ℝ) : Prop :=
  ∃ r : Fin A → Fin (2 * T + 1),
    ∀ i g : Fin A,
      w i g = 0 ∨
      w i g = ((r i).val : ℝ) / (2 * T : ℕ) ∨
      w i g = 1

/-- Every fixed-grid source value is in the unit interval required by the
replication and fairness transfer lemmas. -/
theorem threeValueGrid_unit_interval {A T : ℕ} (hT : 0 < T)
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w) :
    ∀ i g : Fin A, 0 ≤ w i g ∧ w i g ≤ 1 := by
  obtain ⟨r, hr⟩ := hgrid
  intro i g
  rcases hr i g with hzero | hmid | hone
  · simp [hzero]
  · rw [hmid]
    have hdenNat : 0 < 2 * T := by omega
    have hden : 0 < ((2 * T : ℕ) : ℝ) := Nat.cast_pos.mpr hdenNat
    have hnum : ((r i).val : ℝ) ≤ (2 * T : ℕ) := by
      exact_mod_cast Nat.le_of_lt_succ (r i).isLt
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hden),
      (div_le_iff₀ hden).2 (by simpa using hnum)⟩
  · simp [hone]

/-- Scaling the goods shift gives at most three integer levels per agent,
all in one fixed finite interval. -/
theorem goodsShift_three_integer_values {A T : ℕ} (hT : 0 < T)
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w) :
    ∃ r : Fin A → Fin (2 * T + 1),
      ∀ i g : Fin A,
        ∃ k : ℕ, k ≤ 4 * T ∧
          ((2 * T : ℕ) : ℝ) * goodsShift w i g = (k : ℝ) := by
  obtain ⟨r, hr⟩ := hgrid
  refine ⟨r, ?_⟩
  intro i g
  let C : ℕ := 2 * T
  have hC : 0 < C := by dsimp [C]; omega
  have hCne : ((C : ℝ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)
  rcases hr i g with hzero | hmid | hone
  · refine ⟨C, by dsimp [C]; omega, ?_⟩
    simp [goodsShift, hzero, C]
  · refine ⟨C + (r i).val, by
        have := (r i).isLt
        dsimp [C]
        omega, ?_⟩
    have hfrac : (C : ℝ) * (((r i).val : ℝ) / C) = (r i).val := by
      field_simp [hCne]
    change (C : ℝ) * (w i g + 1) = (C + (r i).val : ℕ)
    rw [hmid]
    change (C : ℝ) * (((r i).val : ℝ) / C + 1) =
      ((C + (r i).val : ℕ) : ℝ)
    rw [mul_add, hfrac]
    push_cast
    ring
  · refine ⟨2 * C, by dsimp [C]; omega, ?_⟩
    simp [goodsShift, hone, C]
    ring

/-- Scaling the negative chore utility table gives the same fixed integer
range in absolute value. -/
theorem choresUtility_three_integer_values {A T : ℕ} (hT : 0 < T)
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w) :
    ∃ r : Fin A → Fin (2 * T + 1),
      ∀ i g : Fin A,
        ∃ k : ℕ, k ≤ 4 * T ∧
          ((2 * T : ℕ) : ℝ) * choresUtility w i g = - (k : ℝ) := by
  obtain ⟨r, hr⟩ := hgrid
  refine ⟨r, ?_⟩
  intro i g
  let C : ℕ := 2 * T
  have hC : 0 < C := by dsimp [C]; omega
  have hCne : ((C : ℝ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hC)
  rcases hr i g with hzero | hmid | hone
  · refine ⟨2 * C, by dsimp [C]; omega, ?_⟩
    simp [choresUtility, hzero, C]
    ring
  · refine ⟨2 * C - (r i).val, by
        have := (r i).isLt
        dsimp [C]
        omega, ?_⟩
    have hrle : (r i).val ≤ C := by
      have := (r i).isLt
      dsimp [C]
      omega
    have hfrac : (C : ℝ) * (((r i).val : ℝ) / C) = (r i).val := by
      field_simp [hCne]
    change (C : ℝ) * (w i g - 2) = - ((2 * C - (r i).val : ℕ) : ℝ)
    rw [hmid]
    change (C : ℝ) * (((r i).val : ℝ) / C - 2) =
      - ((2 * C - (r i).val : ℕ) : ℝ)
    rw [mul_sub, hfrac]
    rw [Nat.cast_sub (by omega : (r i).val ≤ 2 * C)]
    push_cast
    ring
  · refine ⟨C, by dsimp [C]; omega, ?_⟩
    simp [choresUtility, hone, C]
    ring

end FairDivision.FE.Hardness
