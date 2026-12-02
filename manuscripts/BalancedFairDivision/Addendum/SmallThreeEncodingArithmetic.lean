import BalancedFairDivision.Addendum.Definitions

/-! Integer residual capacities for the three-position rounding encoding. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.SmallThreeRoundingEncoding

open FairDivision

/-- Subtract an integral core from the exact row sum, in thirds of an item. -/
theorem natural_residual {m c : ℕ} {mass : ℝ} (hmass : mass = (m : ℝ) / 3 - c)
    (h0 : 0 ≤ mass) : c ≤ m / 3 ∧
      3 * mass = ((3 * (m / 3 - c) + m % 3 : ℕ) : ℝ) := by
  have mul_le : (3 : ℝ) * c ≤ m := by linarith
  have hNat : 3 * c ≤ m := by exact_mod_cast mul_le
  have hc : c ≤ m / 3 := by omega
  refine ⟨hc, ?_⟩
  rw [hmass, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc]
  have decompose : 3 * (m / 3) + m % 3 = m := by omega
  have cast_decompose : (3 : ℝ) * ((m / 3 : ℕ) : ℝ) + (m % 3 : ℕ) = m := by
    exact_mod_cast decompose
  push_cast
  linarith

/-- Remove a forced core from the two balanced sizes of a complete bundle. -/
theorem balanced_size_iff_residual_bounds {m c j : ℕ} (hc : c ≤ m / 3) :
    c + j = m / 3 ∨ c + j = upperSize 3 m ↔
      m / 3 - c ≤ j ∧ j ≤ m / 3 - c + (if m % 3 = 0 then 0 else 1) := by
  unfold upperSize
  split_ifs <;> omega

/-- Equal-size subsets of a set with at most three elements are one-close. -/
theorem card_sdiff_le_one_of_le_three {α : Type*} [DecidableEq α]
    {A B S : Finset α} (hA : A ⊆ S) (hB : B ⊆ S)
    (hcard : A.card = B.card) (hS : S.card ≤ 3) : (A \ B).card ≤ 1 := by
  by_cases ha : A.card ≤ 1
  · exact (Finset.card_le_card Finset.sdiff_subset).trans ha
  · have hs : A \ B ⊆ S \ B := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨hA (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
    have hle := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset hB] at hle
    omega

end FairDivision.BF.Addendum.SmallThreeRoundingEncoding
