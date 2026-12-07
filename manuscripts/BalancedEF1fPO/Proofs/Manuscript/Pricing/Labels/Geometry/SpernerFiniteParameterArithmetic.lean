import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Geometry.SpernerManuscriptAnalyticData
import Mathlib.Tactic

/-! Pure exact denominator and size identities used by the integer mesh budget. -/
set_option autoImplicit false

namespace FairDivision.FE.SpernerFiniteParameterWords

open FairDivision.FE SpernerSlotScoreParameterRAM
/-- Denominator of the manuscript baseline welfare weight. -/
def rhoDen (n m V : ℕ) : ℕ :=
  4 * n * (1 + 8 * (m / n + 2) * V +
    8 * (n - 1) * (m / n + 1) * V)

/-- Taking a minimum of three positive reciprocals takes the maximum
of their positive integer denominators. -/
def deltaDen (n m V D : ℕ) : ℕ :=
  max (32 * rhoDen n m V)
    (max (32 * n * (n + 3)) (4 * D * rhoDen n m V))

def lambdaDen (n m V D : ℕ) : ℕ :=
  2 * deltaDen n m V D * (n + m) * (4 * V + 1) ^ 2

theorem rhoDen_pos (n m V : ℕ) (hn : 0 < n) : 0 < rhoDen n m V := by
  unfold rhoDen
  positivity

theorem deltaDen_pos (n m V D : ℕ) (hn : 0 < n) :
    0 < deltaDen n m V D :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) (rhoDen_pos n m V hn))
    (le_max_left _ _)

theorem lambdaDen_pos (n m V D : ℕ) (hn : 0 < n) :
    0 < lambdaDen n m V D := by
  have hδ := deltaDen_pos n m V D hn
  unfold lambdaDen
  positivity

theorem rho_eq_reciprocal (n m V : ℕ) (hn : 0 < n) :
    membershipRho n (2 * (((m / n : ℕ) : ℚ) + 2) * V)
      (2 * (((m / n : ℕ) : ℚ) + 1) * V) =
        1 / (rhoDen n m V : ℚ) := by
  unfold membershipRho membershipGamma rhoDen
  push_cast
  field_simp
  ring

private theorem min_reciprocal (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    min (1 / a) (1 / b) = 1 / max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right]
    exact one_div_le_one_div_of_le ha hab
  · rw [max_eq_left hba, min_eq_left]
    exact one_div_le_one_div_of_le hb hba

theorem delta_eq_reciprocal (n m V D : ℕ) (hn : 0 < n) (hD : 0 < D) :
    membershipDelta n D (1 / (rhoDen n m V : ℚ)) =
      1 / (deltaDen n m V D : ℚ) := by
  have hR : (0 : ℚ) < rhoDen n m V := by exact_mod_cast rhoDen_pos n m V hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have h1 : (1 / (rhoDen n m V : ℚ)) / 32 =
      1 / (32 * (rhoDen n m V : ℚ)) := by ring
  have h2 : membershipGamma / (8 * (n : ℚ) * (n + 3)) =
      1 / (32 * (n : ℚ) * (n + 3)) := by
    unfold membershipGamma
    field_simp <;> ring
  have h3 : (1 / (rhoDen n m V : ℚ)) / (4 * D) =
      1 / (4 * (D : ℚ) * rhoDen n m V) := by ring
  rw [membershipDelta, h1, h2, h3,
    min_reciprocal _ _ (by positivity) (by positivity),
    min_reciprocal _ _ (by positivity) (by positivity)]
  simp [deltaDen, Nat.cast_max, Nat.cast_add, Nat.cast_mul]

theorem lambda_eq_reciprocal (n m V D : ℕ) (hn : 0 < n) :
    (1 / (deltaDen n m V D : ℚ)) /
      (2 * dualSquareBound n m (V : ℚ)) =
        1 / (lambdaDen n m V D : ℚ) := by
  unfold lambdaDen dualSquareBound
  push_cast
  rw [div_div]
  congr 1
  ring

def base (n m V D : ℕ) : ℕ := n + m + V + D + 1024
def bound (n m V D : ℕ) : ℕ := base n m V D ^ 1024

/-- Ordinary polynomial numerical bounds for every raw intermediate. -/
theorem numeric_bounds (n m V D : ℕ) :
    let A := base n m V D
    n ≤ A ∧ m ≤ A ∧ V ≤ A ∧ D ≤ A ∧ m / n ≤ A ∧ n - 1 ≤ A ∧
      rhoDen n m V ≤ A ^ 6 ∧
      32 * rhoDen n m V ≤ A ^ 8 ∧
      32 * n * (n + 3) ≤ A ^ 8 ∧
      4 * D * rhoDen n m V ≤ A ^ 8 ∧
      deltaDen n m V D ≤ A ^ 8 ∧ lambdaDen n m V D ≤ A ^ 12 := by
  dsimp only
  let A := base n m V D
  have hA : 1024 ≤ A := by dsimp [A, base]; omega
  have hn : n ≤ A := by dsimp [A, base]; omega
  have hm : m ≤ A := by dsimp [A, base]; omega
  have hV : V ≤ A := by dsimp [A, base]; omega
  have hD : D ≤ A := by dsimp [A, base]; omega
  have wider (i j : ℕ) (h : i ≤ j) : A ^ i ≤ A ^ j := Nat.pow_le_pow_right (by omega) h
  have hr : m / n ≤ A := (Nat.div_le_self m n).trans hm
  have hp : n - 1 ≤ A := (Nat.sub_le n 1).trans hn
  have hR : rhoDen n m V ≤ A ^ 6 := by
    have hsmall : 1 + 8 * (m / n + 2) * V +
        8 * (n - 1) * (m / n + 1) * V ≤ A ^ 4 := by
      have h1 : 8 * (m / n + 2) * V ≤ 24 * A ^ 2 := by
        calc
          _ ≤ 8 * (3 * A) * A := by gcongr <;> omega
          _ = _ := by ring
      have h2 : 8 * (n - 1) * (m / n + 1) * V ≤ 16 * A ^ 3 := by
        calc
          _ ≤ 8 * A * (2 * A) * A := by gcongr <;> omega
          _ = _ := by ring
      have h23 := wider 2 3 (by decide)
      have h03 : 1 ≤ A ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc
        _ ≤ 41 * A ^ 3 := by omega
        _ ≤ A * A ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    unfold rhoDen
    calc
      _ ≤ 4 * A * A ^ 4 := Nat.mul_le_mul (by omega) hsmall
      _ ≤ (A * A) * A ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = A ^ 6 := by ring
  have hZ1 : 32 * rhoDen n m V ≤ A ^ 8 := by
    calc
      _ ≤ 32 * A ^ 6 := Nat.mul_le_mul_left _ hR
      _ ≤ A ^ 2 * A ^ 6 := Nat.mul_le_mul_right _ ((show 32 ≤ A by omega).trans (Nat.le_self_pow (by decide) _))
      _ = _ := by ring
  have hZ2 : 32 * n * (n + 3) ≤ A ^ 8 := by
    calc
      _ ≤ 32 * A * (4 * A) := by gcongr <;> omega
      _ = 128 * A ^ 2 := by ring
      _ ≤ A ^ 6 * A ^ 2 := Nat.mul_le_mul_right _ ((show 128 ≤ A by omega).trans (Nat.le_self_pow (by decide) _))
      _ = _ := by ring
  have hZ3 : 4 * D * rhoDen n m V ≤ A ^ 8 := by
    calc
      _ ≤ 4 * A * A ^ 6 := by gcongr
      _ ≤ A * A * A ^ 6 := by gcongr <;> omega
      _ = _ := by ring
  have hZ : deltaDen n m V D ≤ A ^ 8 := by
    simp only [deltaDen, max_le_iff]
    exact ⟨hZ1, hZ2, hZ3⟩
  have hL : lambdaDen n m V D ≤ A ^ 12 := by
    have hM : 4 * V + 1 ≤ 5 * A := by omega
    unfold lambdaDen
    calc
      _ ≤ 2 * A ^ 8 * (2 * A) * (5 * A) ^ 2 := by gcongr <;> omega
      _ = 100 * A ^ 11 := by ring
      _ ≤ A * A ^ 11 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact ⟨hn, hm, hV, hD, hr, hp, hR, hZ1, hZ2, hZ3, hZ, hL⟩


end FairDivision.FE.SpernerFiniteParameterWords
