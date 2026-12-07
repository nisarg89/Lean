import FairDivision.Definitions

/-!
# Shared finite-copy averaging and allowed-entry filtering

These are the original projection proofs, with the size of the interior
population made explicit. The historical two-stage and current single-stage
facades supply their actual original/interior coordinates to ONE proof.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.CopyProjection

/-- Average the original and interior populations over k copied columns. -/
noncomputable def projected {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ)
    (i g : Fin n) : ℝ :=
  (∑ c : Fin k, ((∑ a : Fin k, original i a g c) +
    (∑ t : Fin L, interior i t g c))) / (k : ℝ)

theorem projected_nonneg {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ)
    (hOriginal : ∀ i a g c, 0 ≤ original i a g c)
    (hInterior : ∀ i t g c, 0 ≤ interior i t g c) (i g : Fin n) :
    0 ≤ projected original interior i g := by
  unfold projected
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro c _
    exact add_nonneg (Finset.sum_nonneg (fun a _ => hOriginal i a g c))
      (Finset.sum_nonneg (fun t _ => hInterior i t g c))
  · exact Nat.cast_nonneg _

/-- The original finite averaging proof, independent of the interior count. -/
theorem projected_column_le_one {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ) (hk : 0 < k)
    (hCopies : ∀ g c,
      (∑ i : Fin n, ∑ a : Fin k, original i a g c) +
        (∑ i : Fin n, ∑ t : Fin L, interior i t g c) ≤ 1)
    (g : Fin n) : (∑ i : Fin n, projected original interior i g) ≤ 1 := by
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hCopiesSum :
      (∑ c : Fin k, ((∑ i : Fin n, ∑ a : Fin k, original i a g c) +
        (∑ i : Fin n, ∑ t : Fin L, interior i t g c))) ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _c : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun c _ => hCopies g c)
      _ = (k : ℝ) := by simp
  have hSwap :
      (∑ i : Fin n, ∑ c : Fin k, ((∑ a : Fin k, original i a g c) +
        (∑ t : Fin L, interior i t g c))) =
      ∑ c : Fin k, ((∑ i : Fin n, ∑ a : Fin k, original i a g c) +
        (∑ i : Fin n, ∑ t : Fin L, interior i t g c)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  unfold projected
  rw [← Finset.sum_div, hSwap]
  exact (div_le_iff₀ hkreal).mpr (by simpa using hCopiesSum)

/-- The original population partition proof, for either interior count. -/
theorem nonreference_column_le_one {n k L A : ℕ}
    (code : (((Fin n × Fin k) ⊕ (Fin n × Fin k)) ⊕ (Fin n × Fin L)) ≃ Fin A)
    (row : Fin A → ℝ) (h0 : ∀ a, 0 ≤ row a) (hMass : (∑ a, row a) = 1) :
    (∑ i : Fin n, ∑ a : Fin k, row (code (.inl (.inl (i, a))))) +
      (∑ i : Fin n, ∑ t : Fin L, row (code (.inr (i, t)))) ≤ 1 := by
  have hAll := (Equiv.sum_comp code row).trans hMass
  have hRef : 0 ≤ ∑ i : Fin n, ∑ a : Fin k, row (code (.inl (.inr (i, a)))) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ => h0 _))
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at hAll
  linarith

/-- The original good-population partition proof, independent of value levels. -/
theorem originalGood_row_le_one {n k U Z A : ℕ}
    (code : (((Fin n × Fin k) ⊕ Fin U) ⊕ Fin Z) ≃ Fin A)
    (row : Fin A → ℝ) (h0 : ∀ g, 0 ≤ row g) (hMass : (∑ g, row g) = 1) :
    (∑ g : Fin n, ∑ c : Fin k, row (code (.inl (.inl (g, c))))) ≤ 1 := by
  have hAll := (Equiv.sum_comp code row).trans hMass
  have hUniversal : 0 ≤ ∑ g : Fin U, row (code (.inl (.inr g))) :=
    Finset.sum_nonneg (fun g _ => h0 _)
  have hZero : 0 ≤ ∑ g : Fin Z, row (code (.inr g)) :=
    Finset.sum_nonneg (fun g _ => h0 _)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at hAll
  linarith

/-- The original weighted source-projection finite-sum identity, shared once. -/
theorem projected_weighted_eq {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    (∑ g, w g * projected original interior i g) =
      ((∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, w g * original i a g c) +
        (∑ t : Fin L, ∑ g : Fin n, ∑ c : Fin k, w g * interior i t g c)) / (k : ℝ) := by
  unfold projected
  simp only [← mul_div_assoc, Finset.mul_sum, mul_add]
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_add_distrib]
  congr 1
  · calc
      _ = ∑ g : Fin n, ∑ a : Fin k, ∑ c : Fin k, w g * original i a g c := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  · calc
      _ = ∑ g : Fin n, ∑ t : Fin L, ∑ c : Fin k, w g * interior i t g c := by
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]

/-- Every source row has the original-copy quota plus its interior allowance. -/
theorem projected_row_le {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ) (hk : 0 < k)
    (hOriginal : ∀ i a, (∑ g : Fin n, ∑ c : Fin k, original i a g c) ≤ 1)
    (hInterior : ∀ i t, (∑ g : Fin n, ∑ c : Fin k, interior i t g c) ≤ 1)
    (i : Fin n) : (∑ g, projected original interior i g) ≤ 1 + (L : ℝ) / (k : ℝ) := by
  have hkReal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hO : (∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, original i a g c) ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _a : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hOriginal i a)
      _ = _ := by simp
  have hI : (∑ t : Fin L, ∑ g : Fin n, ∑ c : Fin k, interior i t g c) ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ _t : Fin L, (1 : ℝ) := Finset.sum_le_sum (fun t _ => hInterior i t)
      _ = _ := by simp
  have hWeighted := projected_weighted_eq original interior (fun _ => 1) i
  simp only [one_mul] at hWeighted
  rw [hWeighted]
  calc
    _ ≤ ((k : ℝ) + (L : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add hO hI) hkReal.le
    _ = 1 + (L : ℝ) / (k : ℝ) := by field_simp

/-- Nonnegative interior holdings can only add source utility to the average. -/
theorem copiedUtility_le_projected {n k L : ℕ}
    (original : Fin n → Fin k → Fin n → Fin k → ℝ)
    (interior : Fin n → Fin L → Fin n → Fin k → ℝ) (w : Fin n → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hI : ∀ i t g c, 0 ≤ interior i t g c)
    (i : Fin n) :
    (∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, original i a g c * w g) / (k : ℝ) ≤
      ∑ g, w g * projected original interior i g := by
  have hI0 : 0 ≤ ∑ t : Fin L, ∑ g : Fin n, ∑ c : Fin k, w g * interior i t g c :=
    Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun g _ =>
      Finset.sum_nonneg (fun c _ => mul_nonneg (hw g) (hI i t g c))))
  rw [projected_weighted_eq]
  have hComm : (∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, original i a g c * w g) =
      ∑ a : Fin k, ∑ g : Fin n, ∑ c : Fin k, w g * original i a g c := by
    simp only [mul_comm]
  rw [hComm]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hI0) (Nat.cast_nonneg _)

/-- Delete precisely the positive-price, zero-value source pairs. -/
noncomputable def retained {n : ℕ} (u : Fin n → Fin n → ℝ)
    (q : Fin n → ℝ) (Y : Fin n → Fin n → ℝ) (i g : Fin n) : ℝ := by
  classical
  exact if q g = 0 ∨ 0 < u i g then Y i g else 0

theorem retained_nonneg {n : ℕ} (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ) (hY : ∀ i g, 0 ≤ Y i g) (i g : Fin n) :
    0 ≤ retained u q Y i g := by
  classical
  unfold retained
  split_ifs
  · exact hY i g
  · exact le_rfl

theorem retained_le {n : ℕ} (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ) (hY : ∀ i g, 0 ≤ Y i g) (i g : Fin n) :
    retained u q Y i g ≤ Y i g := by
  classical
  unfold retained
  split_ifs
  · exact le_rfl
  · exact hY i g

theorem retained_column_le_one {n : ℕ} (u : Fin n → Fin n → ℝ) (q : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ) (hY : ∀ i g, 0 ≤ Y i g)
    (hColumn : ∀ g, (∑ i, Y i g) ≤ 1) (g : Fin n) :
    (∑ i, retained u q Y i g) ≤ 1 := by
  calc
    _ ≤ ∑ i, Y i g := Finset.sum_le_sum (fun i _ => retained_le u q Y hY i g)
    _ ≤ 1 := hColumn g

theorem retained_zero_of_forbidden {n : ℕ} (u : Fin n → Fin n → ℝ)
    (q : Fin n → ℝ) (Y : Fin n → Fin n → ℝ) (i g : Fin n)
    (hq : q g ≠ 0) (hu : ¬ 0 < u i g) : retained u q Y i g = 0 := by
  classical
  simp [retained, hq, hu]

/-- This is the existing zero-utility deletion proof, now shared once. -/
theorem retained_utility_eq {n : ℕ} (u : Fin n → Fin n → ℝ)
    (q : Fin n → ℝ) (Y : Fin n → Fin n → ℝ)
    (hu0 : ∀ i g, 0 ≤ u i g) (i : Fin n) :
    (∑ g, u i g * retained u q Y i g) = ∑ g, u i g * Y i g := by
  apply Finset.sum_congr rfl
  intro g _
  by_cases hAllowed : q g = 0 ∨ 0 < u i g
  · simp [retained, hAllowed]
  · have hZero : u i g = 0 := by
      push_neg at hAllowed
      exact le_antisymm hAllowed.2 (hu0 i g)
    simp [retained, hAllowed, hZero]

end FairDivision.FE.Hardness.CopyProjection
