import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Uniform mesh scale for computational KKM

This isolates the paper's choice of a power-of-two Sperner mesh. The
coefficient bound `D` is fixed by the original instance, independently of
the queried vertex coordinates. The triangulation and its End-of-Line
implementation are separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- A power-of-two mesh denominator large enough for a positive LP gap
of `1 / D`. -/
def spernerMeshScale (n D : ℕ) : ℕ := 2 ^ Nat.size (4 * n * D)

theorem spernerMeshScale_gt (n D : ℕ) :
    4 * n * D < spernerMeshScale n D := by
  exact Nat.lt_size_self (4 * n * D)

/-- The selected denominator has just one more binary digit than the
uniform bound from which it is computed. -/
theorem spernerMeshScale_size (n D : ℕ) :
    Nat.size (spernerMeshScale n D) = Nat.size (4 * n * D) + 1 := by
  exact Nat.size_pow

theorem spernerMeshScale_pos (n D : ℕ) :
    0 < spernerMeshScale n D := by
  exact pow_pos (by norm_num : 0 < (2 : ℕ)) _

/-- A Sperner cell of diameter at most `2n/q` is smaller than the
positive basic-solution gap `1/D`. -/
theorem spernerMeshScale_below_gap (n D : ℕ)
    (hD : 0 < D) :
    (2 * (n : ℚ)) / (spernerMeshScale n D : ℚ) < 1 / (D : ℚ) := by
  have hq : 4 * n * D < spernerMeshScale n D := spernerMeshScale_gt n D
  have hq' : 2 * n * D < spernerMeshScale n D := by
    have hsmall : 2 * n * D ≤ 4 * n * D := by nlinarith [Nat.zero_le (n * D)]
    exact lt_of_le_of_lt hsmall hq
  have hqrat : (2 * (n : ℚ)) * (D : ℚ) <
      (spernerMeshScale n D : ℚ) := by exact_mod_cast hq'
  have hqpos : (0 : ℚ) < spernerMeshScale n D := by
    exact_mod_cast spernerMeshScale_pos n D
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  apply (div_lt_div_iff₀ hqpos hDpos).mpr
  nlinarith

end FairDivision.FE
