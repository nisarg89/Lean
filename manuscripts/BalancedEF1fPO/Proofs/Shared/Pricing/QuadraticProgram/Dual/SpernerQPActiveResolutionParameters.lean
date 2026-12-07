import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteQueryHeight
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPActiveSetFromGap
import Mathlib.Tactic

/-!
# Explicit FE active-row resolution parameters

A common input height bounds every rational QP right-hand-side denominator.
Given any numeric cap on the selected QP coordinates, one eighth of the
rational slack gap is a positive coordinate accuracy and satisfies the
strict four-times-accuracy condition required by active-row detection.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476Proofs.RationalArithmeticBounds

/-- The literal FE row right-hand sides have a uniform input-derived
canonical denominator bound. -/
theorem spernerQPRhs_den_le_concrete_height {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho M₀ lam : ℚ)
    (w : Fin n → ℚ) (H : ℕ)
    (hn : n ≤ H) (hm : m ≤ H)
    (hv : ∀ i g, Height (v i g) H)
    (hrho : Height rho H) (hMheight : Height M₀ H)
    (hlamHeight : Height lam H) (hw : ∀ i, Height (w i) H)
    (row : SpernerQPRow n m) :
    ((spernerQPRhs v rho M₀ row).eval w).den ≤ 4 * H ^ 6 := by
  have hcomponents := spernerQPConcrete_components_height
    v rho M₀ lam w H hn hm hv hrho hMheight hlamHeight hw
  exact (hcomponents.2.2.2 row).2

/-- One eighth of the minimum positive rational slack implied by
coordinate and right-hand-side denominator caps. -/
def spernerQPActiveResolutionEta (D C : ℕ) : ℚ :=
  ((1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2) / 8

/-- The explicit accuracy is positive and strictly separates zero slack
from every positive slack under the denominator bounds. -/
theorem spernerQPActiveResolutionEta_spec
    (D C : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C) :
    0 < spernerQPActiveResolutionEta D C ∧
      4 * spernerQPActiveResolutionEta D C <
        (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2 := by
  have hDpos : 0 < D := by omega
  have hCpos : 0 < C := by omega
  have hden : 0 < D ^ 2 * C :=
    Nat.mul_pos (pow_pos hDpos 2) hCpos
  have hdenQ : (0 : ℚ) < ((D ^ 2 * C : ℕ) : ℚ) := by
    exact_mod_cast hden
  have hgap : (0 : ℚ) <
      (1 : ℚ) / ((D ^ 2 * C : ℕ) : ℚ) ^ 2 :=
    div_pos (by norm_num) (pow_pos hdenQ 2)
  dsimp [spernerQPActiveResolutionEta]
  constructor
  · positivity
  · nlinarith

end FairDivision.FE
