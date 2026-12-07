import FairDivision.Computation.Optimization.Convexity.PotentialSpread

/-!
# Common-shift normalization of an exact-balance dual

When `n ∣ m`, adding the same constant to every price and subtracting it
from every row potential preserves both constraints and the dual objective,
provided the original and shifted potentials stay nonpositive.
-/

set_option autoImplicit false

namespace FairDivision.Optimization

/-- Subtract a common constant from every row potential. -/
def shiftedPotential {n : ℕ} (ξ : Fin n → ℝ) (c : ℝ) : Fin n → ℝ :=
  fun i => ξ i - c

/-- Add the same constant to every item price. -/
def shiftedPrice {m : ℕ} (p : Fin m → ℝ) (c : ℝ) : Fin m → ℝ :=
  fun g => p g + c

theorem shiftedDualFeasible {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (c : ℝ)
    (hd : DualFeasible v α ξ p) :
    DualFeasible v α (shiftedPotential ξ c) (shiftedPrice p c) := by
  intro i g
  have h := hd i g
  dsimp [shiftedPotential, shiftedPrice]
  linarith

theorem shiftedTight {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α ξ : Fin n → ℝ)
    (p : Fin m → ℝ) (c : ℝ) (A : Allocation n m)
    (htight : ∀ i : Fin n, ∀ g ∈ bundle A i,
      ξ i + p g = α i * v i g) :
    ∀ i : Fin n, ∀ g ∈ bundle A i,
      shiftedPotential ξ c i + shiftedPrice p c g =
        α i * v i g := by
  intro i g hg
  have h := htight i g hg
  dsimp [shiftedPotential, shiftedPrice]
  linarith

/-- At exact balance, a common shift preserving nonpositive potentials
leaves the dual objective unchanged. -/
theorem balancedDualObjective_shift_exact {n m : ℕ}
    (hdiv : n ∣ m) (ξ : Fin n → ℝ) (p : Fin m → ℝ)
    (c : ℝ) (hξ : ∀ i, ξ i ≤ 0) (hc : ∀ i, ξ i ≤ c) :
    balancedDualObjective (shiftedPotential ξ c) (shiftedPrice p c) =
      balancedDualObjective ξ p := by
  have hm : m = n * (m / n) := (Nat.mul_div_cancel' hdiv).symm
  have hmR : (m : ℝ) = (n : ℝ) * ((m / n : ℕ) : ℝ) := by
    exact_mod_cast hm
  have hmax1 (i : Fin n) : max (ξ i) 0 = 0 :=
    max_eq_right (hξ i)
  have hmax2 (i : Fin n) : max (shiftedPotential ξ c i) 0 = 0 :=
    max_eq_right (by dsimp [shiftedPotential]; linarith [hc i])
  unfold balancedDualObjective
  simp_rw [hmax1, hmax2]
  simp only [shiftedPotential, shiftedPrice, add_zero, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hmR]
  ring

end FairDivision.Optimization
