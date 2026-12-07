import FairDivision.Definitions

/-!
# One source-budget calculation for either interior population

This is the original sharp expenditure proof with the number L of interior
rows per source agent exposed. Neither the fill order nor any coefficient
has changed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Exact retained, selected-fill, and correction expenditure calculation. -/
theorem source_spending_constant {n k L : ℕ}
    (i : Fin n) (M B D retained finalCost : ℝ)
    (hk : 0 < k) (hM : 0 ≤ M)
    (hD : (k : ℝ) * D ≤ B)
    (hretained : retained ≤
      ((k : ℝ) + (L : ℝ) * M) / k)
    (hfinal : finalCost ≤ retained + M * D +
      M * (2 * n * ((((n * L : ℕ) : ℝ) + B) / k))) :
    finalCost ≤ 1 + M * (2 * n + 1) *
      ((((n * L : ℕ) : ℝ) + B) / k) := by
  have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn : 1 ≤ n := by
    have := i.isLt
    omega
  have hcountNat : L ≤ n * L := by
    calc
      L = 1 * L := by omega
      _ ≤ n * L := Nat.mul_le_mul_right _ hn
  have hcount :
      ((L : ℝ)) ≤ ((n * L : ℕ) : ℝ) := by
    exact_mod_cast hcountNat
  have hDdiv : D ≤ B / k :=
    (le_div_iff₀ hkreal).2 (by nlinarith [hD])
  have hinterp :
      ((L : ℝ) * M) / k ≤
        (((n * L : ℕ) : ℝ) * M) / k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcount hM) (le_of_lt hkreal)
  have hDcost : M * D ≤ M * (B / k) :=
    mul_le_mul_of_nonneg_left hDdiv hM
  have hretained' : retained ≤
      1 + ((L : ℝ) * M) / k := by
    calc
      retained ≤ ((k : ℝ) + (L : ℝ) * M) / k := hretained
      _ = 1 + ((L : ℝ) * M) / k := by rw [add_div, div_self hkreal.ne']
  have hcombined :
      ((L : ℝ) * M) / k + M * D ≤
        M * ((((n * L : ℕ) : ℝ) + B) / k) := by
    calc
      _ ≤ (((n * L : ℕ) : ℝ) * M) / k +
          M * (B / k) := add_le_add hinterp hDcost
      _ = M * ((((n * L : ℕ) : ℝ) + B) / k) := by ring
  calc
    finalCost ≤ retained + M * D +
        M * (2 * n * ((((n * L : ℕ) : ℝ) + B) / k)) := hfinal
    _ ≤ 1 + M * ((((n * L : ℕ) : ℝ) + B) / k) +
        M * (2 * n * ((((n * L : ℕ) : ℝ) + B) / k)) := by
          linarith [hretained', hcombined]
    _ = 1 + M * (2 * n + 1) *
        ((((n * L : ℕ) : ℝ) + B) / k) := by ring


end FairDivision.FE.Hardness
