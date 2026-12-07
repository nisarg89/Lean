import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessThreeValueGrid

/-!
# Exact three-level shifted alphabets

The bounded-integer-range theorem is useful for encoding length. These
statements retain the manuscript's stronger promise: each agent uses at
most three values, with one agent-specific middle level.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Scaled goods values lie in the exact three-level alphabet
`{C,C+rᵢ,2C}`, where `C=2T`. -/
theorem goodsShift_exact_three_levels {A T : ℕ} (hT : 0 < T)
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w) :
    ∃ r : Fin A → Fin (2 * T + 1),
      ∀ i g : Fin A,
        ((2 * T : ℕ) : ℝ) * goodsShift w i g = ((2 * T : ℕ) : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * goodsShift w i g =
          ((2 * T : ℕ) : ℝ) + ((r i).val : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * goodsShift w i g =
          2 * ((2 * T : ℕ) : ℝ) := by
  obtain ⟨r, hr⟩ := hgrid
  refine ⟨r, ?_⟩
  let C : ℕ := 2 * T
  have hC : (C : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by dsimp [C]; omega)
  intro i g
  rcases hr i g with hzero | hmid | hone
  · left
    simp [goodsShift, hzero]
  · right
    left
    change (C : ℝ) * (w i g + 1) = (C : ℝ) + ((r i).val : ℝ)
    change w i g = ((r i).val : ℝ) / (C : ℝ) at hmid
    rw [hmid]
    field_simp [hC]
    ring
  · right
    right
    simp [goodsShift, hone]
    ring

/-- Scaled chore utilities lie in the exact three-level alphabet
`{-2C,-2C+rᵢ,-C}`, with the same fixed `C=2T`. -/
theorem choresUtility_exact_three_levels {A T : ℕ} (hT : 0 < T)
    (w : Fin A → Fin A → ℝ) (hgrid : ThreeValueGrid T w) :
    ∃ r : Fin A → Fin (2 * T + 1),
      ∀ i g : Fin A,
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -2 * ((2 * T : ℕ) : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -2 * ((2 * T : ℕ) : ℝ) + ((r i).val : ℝ) ∨
        ((2 * T : ℕ) : ℝ) * choresUtility w i g =
          -((2 * T : ℕ) : ℝ) := by
  obtain ⟨r, hr⟩ := hgrid
  refine ⟨r, ?_⟩
  let C : ℕ := 2 * T
  have hC : (C : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by dsimp [C]; omega)
  intro i g
  rcases hr i g with hzero | hmid | hone
  · left
    simp [choresUtility, hzero]
    ring
  · right
    left
    change (C : ℝ) * (w i g - 2) =
      -2 * (C : ℝ) + ((r i).val : ℝ)
    change w i g = ((r i).val : ℝ) / (C : ℝ) at hmid
    rw [hmid]
    field_simp [hC]
    ring
  · right
    right
    simp [choresUtility, hone]
    ring

end FairDivision.FE.Hardness
