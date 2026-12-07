import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessReplicatedTransfer

/-!
# Constant and replication-count arithmetic for FE Section 4

The manuscript fixes `ε₀ = e/12` and selects an integer `Q` at least
`12/e` and `2A²/c`. These elementary inequalities turn the copied-market
error and efficiency bounds into the robust source promises.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The copied-market envy bound is strictly below the robust source error. -/
theorem copied_envy_parameter_bound
    (e ε₀ : ℝ) (Q : ℕ) (he : 0 < e) (hQ : 0 < Q)
    (hε : ε₀ = e / 12)
    (hQlarge : 12 / e ≤ (Q : ℝ)) :
    2 * ε₀ + 2 / Q ≤ e / 3 ∧ e / 3 < e := by
  have hQpos : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hproduct : 12 ≤ e * Q := by
    simpa only [mul_comm] using (div_le_iff₀ he).mp hQlarge
  have hsmall : 2 / (Q : ℝ) ≤ e / 6 := by
    apply (div_le_iff₀ hQpos).2
    nlinarith
  constructor
  · rw [hε]
    linarith
  · linarith

/-- The replicated integral-PO error fits the robust source promise. -/
theorem copied_efficiency_parameter_bound
    (A Q : ℕ) (c : ℝ) (hA : 0 < A) (hQ : 0 < Q)
    (hc : 0 < c)
    (hQlarge : 2 * (A : ℝ) ^ 2 / c ≤ (Q : ℝ)) :
    2 * (A : ℝ) / Q ≤ c / A := by
  have hApos : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hQpos : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hproduct : 2 * (A : ℝ) ^ 2 ≤ c * Q := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hQlarge
  apply (div_le_iff₀ hQpos).2
  have hscaled : 2 * (A : ℝ) ≤ c * Q / A :=
    (le_div_iff₀ hApos).2 (by nlinarith [hproduct])
  calc
    2 * (A : ℝ) ≤ c * Q / A := hscaled
    _ = (c / A) * Q := by ring

end FairDivision.FE.Hardness
