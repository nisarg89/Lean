import FairDivision.Markets.HyllandZeckhauser.Support.HardnessSpendingComparison

/-!
# Numerical price and weight bounds for robust hardness

These are the finite arithmetic consequences of the universally desirable
goods in the manuscript's expanded market. The market construction must
supply the displayed premises; no expansion or LP existence is assumed here.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Nonnegative welfare weights summing to one have maximum at least `1/A`. -/
theorem maxWeight_ge_reciprocal {A : ℕ} (hA : 0 < A)
    (α : Fin A → ℝ) (αmax : ℝ)
    (hsum : (∑ i : Fin A, α i) = 1)
    (hmax : ∀ i, α i ≤ αmax) :
    1 / (A : ℝ) ≤ αmax := by
  have hsumBound : (1 : ℝ) ≤ (A : ℝ) * αmax := by
    calc
      (1 : ℝ) = ∑ i : Fin A, α i := hsum.symm
      _ ≤ ∑ _i : Fin A, αmax := by
        apply Finset.sum_le_sum
        intro i _
        exact hmax i
      _ = (A : ℝ) * αmax := by simp
  apply (div_le_iff₀ (Nat.cast_pos.mpr hA)).2
  simpa [mul_comm] using hsumBound

/-- If total error is at most half the weighted utility gap, the universal
good's price is at least half that gap. -/
theorem universalPrice_lower
    (δ αmax S P : ℝ)
    (hgap : δ * αmax - S ≤ P)
    (hS : S ≤ δ * αmax / 2) :
    δ * αmax / 2 ≤ P := by
  linarith

/-- Supply and revenue bounds convert a universal-good price bound into an
upper bound on the largest welfare weight, without dividing by small
parameters. This is `αmax ≤ [6/(δθ)] bmax` in the paper. -/
theorem maxWeight_spending_bound
    (δ θ αmax P bmax : ℝ) (hθ : 0 ≤ θ)
    (hprice : δ * αmax ≤ 2 * P)
    (hrevenue : θ * P ≤ 3 * bmax) :
    δ * θ * αmax ≤ 6 * bmax := by
  have hscaled := mul_le_mul_of_nonneg_left hprice hθ
  nlinarith

end FairDivision.FE.Hardness
