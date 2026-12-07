import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessInterpolationVariation

/-!
# One spending step in the robust-hardness interpolation path

This isolates the estimate that combines two adjacent agents' envy bounds
with the two supporting-price inequalities. The total-path estimate will
sum this lemma and use `interpolation_positive_variation_le`.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The two adjacent envy inequalities limit how sharply the changing
valuation mass can fall. This supplies `K = 2e/h` to the variation lemma. -/
theorem interpolation_mass_drop_bound
    (e h du dq : ℝ) (hh : 0 < h)
    (henvy₀ : du ≤ e) (henvy₁ : -e ≤ du + h * dq) :
    (-2 * e) / h ≤ dq := by
  apply (div_le_iff₀ hh).2
  linarith

/-- The absolute spending change along one interpolation edge. `du` is the
current valuation's change between the next and current bundles, and `d`
is the valuation-stage correction `h*(qNext-qCurrent)`. -/
theorem interpolation_spending_step_abs
    (e d du α₀ α₁ αmax s₀ s₁ db : ℝ)
    (he : 0 ≤ e)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hα₀max : α₀ ≤ αmax) (hα₁max : α₁ ≤ αmax)
    (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (henvy₀ : du ≤ e)
    (henvy₁ : -e ≤ du + d)
    (hdual₀ : α₀ * du - s₀ ≤ db)
    (hdual₁ : db ≤ α₁ * (du + d) + s₁) :
    |db| ≤ αmax * (e + max d 0) + s₀ + s₁ := by
  have hd : d ≤ max d 0 := le_max_left _ _
  have hcap : 0 ≤ e + max d 0 := add_nonneg he (le_max_right _ _)
  have hupper₁ : α₁ * (du + d) ≤ α₁ * (e + max d 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hα₁
  have hupper₂ : α₁ * (e + max d 0) ≤ αmax * (e + max d 0) :=
    mul_le_mul_of_nonneg_right hα₁max hcap
  have hlower₁ : α₀ * (-du) ≤ α₀ * (e + max d 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hα₀
  have hlower₂ : α₀ * (e + max d 0) ≤ αmax * (e + max d 0) :=
    mul_le_mul_of_nonneg_right hα₀max hcap
  apply abs_le.mpr
  constructor <;> nlinarith

end FairDivision.FE.Hardness
