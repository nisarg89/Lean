import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentExactHardness

/-!
# Positive row normalization for the external matching source

This is a mathematical adapter for the ordinary rational table encoding.
The old native common-scale lemmas do not permit different row maxima, so
this file proves only that additional rowwise adapter. No HZ hardness,
polynomial-time normalization implementation, or target hardness is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace FEBlueprint.NormalizedSourceFromExisting

open FairDivision.FE FairDivision.FE.Hardness
open FEBlueprint.CurrentExactHardness

/-- A positive agent count makes every finite utility row nonempty. -/
theorem row_values_nonempty {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (i : Fin n) :
    (Finset.univ.image (u i)).Nonempty := by
  exact ⟨u i ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

def rowMaximum {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  (Finset.univ.image (u i)).max' (row_values_nonempty hn u i)

theorem le_rowMaximum {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ)
    (i g : Fin n) : u i g ≤ rowMaximum hn u i :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)

theorem rowMaximum_attained {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ)
    (i : Fin n) : ∃ g, u i g = rowMaximum hn u i := by
  obtain ⟨g, _, hg⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image (u i)) (row_values_nonempty hn u i))
  exact ⟨g, hg⟩

theorem rowMaximum_nonneg {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ)
    (hu : ∀ i g, 0 ≤ u i g) (i : Fin n) : 0 ≤ rowMaximum hn u i :=
  (hu i ⟨0, hn⟩).trans (le_rowMaximum hn u i ⟨0, hn⟩)

/-- An identically zero row is left unchanged; all other rows divide by
exactly their maximum. Every scale is strictly positive. -/
def rowScale {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) (i : Fin n) : ℚ :=
  if rowMaximum hn u i = 0 then 1 else (rowMaximum hn u i)⁻¹

def normalizedTable {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) :
    Fin n → Fin n → ℚ := fun i g => rowScale hn u i * u i g

theorem rowScale_pos {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ)
    (hu : ∀ i g, 0 ≤ u i g) (i : Fin n) : 0 < rowScale hn u i := by
  unfold rowScale
  split_ifs with h
  · exact zero_lt_one
  · exact inv_pos.mpr (lt_of_le_of_ne (rowMaximum_nonneg hn u hu i) (Ne.symm h))

theorem normalizedTable_normalized {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (hu : ∀ i g, 0 ≤ u i g) :
    Normalized (normalizedTable hn u) := by
  constructor
  · intro i g
    refine ⟨mul_nonneg (rowScale_pos hn u hu i).le (hu i g), ?_⟩
    by_cases h : rowMaximum hn u i = 0
    · have hz : u i g = 0 := le_antisymm (by simpa only [h] using le_rowMaximum hn u i g) (hu i g)
      simp [normalizedTable, hz]
    · have hm : 0 < rowMaximum hn u i :=
        lt_of_le_of_ne (rowMaximum_nonneg hn u hu i) (Ne.symm h)
      have hBound := mul_le_mul_of_nonneg_left (le_rowMaximum hn u i g) (inv_nonneg.mpr hm.le)
      simpa [normalizedTable, rowScale, h] using hBound
  · intro i
    by_cases h : rowMaximum hn u i = 0
    · left
      intro g
      have hz : u i g = 0 := le_antisymm (by simpa only [h] using le_rowMaximum hn u i g) (hu i g)
      simp [normalizedTable, hz]
    · right
      obtain ⟨g, hg⟩ := rowMaximum_attained hn u i
      exact ⟨g, by simp [normalizedTable, rowScale, h, hg]⟩

/-- The existing cross-value sum factors an agent-specific positive scale. -/
theorem crossValue_rowScale {n : ℕ} (u x : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) (i j : Fin n) :
    crossValue (fun a g => c a * u a g) x i j = c i * crossValue u x i j := by
  simp only [crossValue, mul_left_comm, Finset.mul_sum]

/-- Matching PO compares the same real doubly stochastic matrices after
positive row scaling. No rational restriction is placed on competitors. -/
theorem matchingPO_rowScale_iff {n : ℕ} (u x : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    IsMatchingPO (fun i g => c i * u i g) x ↔ IsMatchingPO u x := by
  constructor
  · rintro ⟨hx, hPO⟩
    refine ⟨hx, ?_⟩
    intro y hy ⟨hWeak, i, hStrict⟩
    apply hPO y hy
    refine ⟨fun j => ?_, i, ?_⟩
    · simpa only [crossValue_rowScale] using mul_le_mul_of_nonneg_left (hWeak j) (hc j).le
    · simpa only [crossValue_rowScale] using mul_lt_mul_of_pos_left hStrict (hc i)
  · rintro ⟨hx, hPO⟩
    refine ⟨hx, ?_⟩
    intro y hy ⟨hWeak, i, hStrict⟩
    apply hPO y hy
    refine ⟨fun j => ?_, i, ?_⟩
    · simpa only [crossValue_rowScale, mul_le_mul_iff_right₀ (hc j)] using hWeak j
    · simpa only [crossValue_rowScale, mul_lt_mul_iff_right₀ (hc i)] using hStrict

/-- Multiplicative envy uses the same scale for the evaluator's own and
rival bundle and therefore cancels, including at zero own utility. -/
theorem multiplicativeEF_of_rowScale {n : ℕ} (u x : Fin n → Fin n → ℝ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (δ : ℝ)
    (hEF : ∀ i j, crossValue (fun a g => c a * u a g) x i j ≤
      (1 + δ) * crossValue (fun a g => c a * u a g) x i i) :
    ∀ i j, crossValue u x i j ≤ (1 + δ) * crossValue u x i i := by
  intro i j
  apply (mul_le_mul_iff_right₀ (hc i)).mp
  simpa only [crossValue_rowScale, mul_left_comm, mul_assoc] using hEF i j

end FEBlueprint.NormalizedSourceFromExisting

#print axioms FEBlueprint.NormalizedSourceFromExisting.normalizedTable_normalized
#print axioms FEBlueprint.NormalizedSourceFromExisting.matchingPO_rowScale_iff
#print axioms FEBlueprint.NormalizedSourceFromExisting.multiplicativeEF_of_rowScale
