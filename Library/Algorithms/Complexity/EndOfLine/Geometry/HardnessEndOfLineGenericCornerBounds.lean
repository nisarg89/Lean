import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineCornerLipschitz
import Mathlib.Tactic

/-!
# Reusable scalar and coordinate estimates for both corner types

These are formula-level bounds for rational corner mixtures. They reuse
the same quotient identity and cover horizontal and vertical incoming
vectors, avoiding a second analytic proof for the source bend. The actual
vector-specific bounds and denominator margins are discharged separately.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace GenericCornerBounds

open ThreeShellField

/-- Uniform ratio estimate from the two literal affine error budgets. -/
theorem ratio_close (a b d e H δ : ℚ) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hd : H / 2 ≤ d) (he : H / 2 ≤ e)
    (hNum : |a - b| ≤ 2 * δ) (hDen : |d - e| ≤ 4 * δ)
    (hRatio : |b / e| ≤ 1) : |a / d - b / e| ≤ 12 * δ / H := by
  have hdPos : 0 < d := by linarith
  have hePos : 0 < e := by linarith
  have hIdentity := CornerLipschitz.quotient_difference_identity a b d e (ne_of_gt hdPos) (ne_of_gt hePos)
  have hBound : |a / d - b / e| * d ≤ 6 * δ := by
    calc
      _ = |(a / d - b / e) * d| := by rw [abs_mul, abs_of_pos hdPos]
      _ = |(a - b) - (b / e) * (d - e)| := by rw [hIdentity]
      _ ≤ |a - b| + |b / e| * |d - e| := by simpa only [abs_mul] using abs_sub (a - b) ((b / e) * (d - e))
      _ ≤ 2 * δ + 1 * (4 * δ) := add_le_add hNum (mul_le_mul hRatio hDen (abs_nonneg _) (by norm_num))
      _ = 6 * δ := by ring
  have hLower := mul_le_mul_of_nonneg_left hd (abs_nonneg (a / d - b / e))
  apply (le_div_iff₀ hH).mpr
  nlinarith

/-- Affine numerator and denominator error budgets for a corner are
independent of the specific origin of its two vector directions. -/
theorem alpha_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H δ : ℚ)
    (hH : 0 < H) (hδ : 0 ≤ δ)
    (hIX : H / 2 ≤ RationalCornerCut.incomingOffset vertex incoming x H + RationalCornerCut.outgoingOffset vertex outgoing x H)
    (hIY : H / 2 ≤ RationalCornerCut.incomingOffset vertex incoming y H + RationalCornerCut.outgoingOffset vertex outgoing y H)
    (hIncoming : |RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H| ≤ 2 * δ)
    (hOutgoing : |RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H| ≤ 2 * δ)
    (hAlphaY : |RationalCornerCut.alpha vertex incoming outgoing y H| ≤ 1) :
    |RationalCornerCut.alpha vertex incoming outgoing x H - RationalCornerCut.alpha vertex incoming outgoing y H| ≤ 12 * δ / H := by
  apply ratio_close _ _ _ _ H δ hH hδ hIX hIY hOutgoing _ hAlphaY
  have h := abs_add_le
    (RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H)
    (RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H)
  have hIdentity : (RationalCornerCut.incomingOffset vertex incoming x H + RationalCornerCut.outgoingOffset vertex outgoing x H) -
      (RationalCornerCut.incomingOffset vertex incoming y H + RationalCornerCut.outgoingOffset vertex outgoing y H) =
      (RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H) +
      (RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H) := by ring
  rw [hIdentity]
  linarith

/-- Two normalized direction-coordinate bounds control every true-wedge
corner velocity, including an incoming height direction. -/
theorem velocity_coordinate {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H speed : ℚ)
    (hSpeed : 0 ≤ speed) (hAlpha : 0 ≤ RationalCornerCut.alpha vertex incoming outgoing x H ∧
      RationalCornerCut.alpha vertex incoming outgoing x H ≤ 1)
    (i : Fin D) (hIn : |incoming i / squareNorm incoming| ≤ 2)
    (hOut : |outgoing i / squareNorm outgoing| ≤ 2) :
    |RationalCornerCut.velocity vertex incoming outgoing x H speed i| ≤ 2 * speed := by
  let a := RationalCornerCut.alpha vertex incoming outgoing x H
  let vin := incoming i / squareNorm incoming
  let vout := outgoing i / squareNorm outgoing
  have hIdentity : RationalCornerCut.velocity vertex incoming outgoing x H speed i =
      speed * (a * vin + (1 - a) * vout) := by
    dsimp [RationalCornerCut.velocity, blend, a, vin, vout]
    ring
  rw [hIdentity, abs_mul, abs_of_nonneg hSpeed]
  have hInner : |a * vin + (1 - a) * vout| ≤ 2 := by
    calc
      _ ≤ |a| * |vin| + |1 - a| * |vout| := by simpa only [abs_mul] using abs_add_le (a * vin) ((1 - a) * vout)
      _ ≤ a * 2 + (1 - a) * 2 := by
        have ha : 0 ≤ 1 - a := sub_nonneg.mpr hAlpha.2
        rw [abs_of_nonneg (show 0 ≤ a from hAlpha.1), abs_of_nonneg ha]
        exact add_le_add (mul_le_mul_of_nonneg_left hIn hAlpha.1)
          (mul_le_mul_of_nonneg_left hOut ha)
      _ = 2 := by ring
  simpa only [mul_comm 2 speed] using mul_le_mul_of_nonneg_left hInner hSpeed

theorem velocity_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H speed A : ℚ)
    (hSpeed : 0 ≤ speed) (hA : 0 ≤ A)
    (hAlpha : |RationalCornerCut.alpha vertex incoming outgoing x H - RationalCornerCut.alpha vertex incoming outgoing y H| ≤ A)
    (i : Fin D) (hIn : |incoming i / squareNorm incoming| ≤ 2)
    (hOut : |outgoing i / squareNorm outgoing| ≤ 2) :
    |RationalCornerCut.velocity vertex incoming outgoing x H speed i -
      RationalCornerCut.velocity vertex incoming outgoing y H speed i| ≤ 4 * speed * A := by
  let da := RationalCornerCut.alpha vertex incoming outgoing x H - RationalCornerCut.alpha vertex incoming outgoing y H
  let vin := incoming i / squareNorm incoming
  let vout := outgoing i / squareNorm outgoing
  have hIdentity : RationalCornerCut.velocity vertex incoming outgoing x H speed i -
      RationalCornerCut.velocity vertex incoming outgoing y H speed i = speed * da * (vin - vout) := by
    dsimp [RationalCornerCut.velocity, blend, da, vin, vout]
    ring
  have hDirections : |vin - vout| ≤ 4 := (abs_sub _ _).trans (by linarith)
  rw [hIdentity, abs_mul, abs_mul, abs_of_nonneg hSpeed]
  have hFirst := mul_le_mul_of_nonneg_left hAlpha hSpeed
  have h := mul_le_mul hFirst hDirections (abs_nonneg _) (mul_nonneg hSpeed hA)
  nlinarith

/-- If the sum of the two raw direction-coordinate magnitudes is at
most C, the shortcut position error is at most H*C times alpha error. -/
theorem cutPoint_close {D : ℕ} (vertex incoming outgoing x y : Fin D → ℚ) (H A C : ℚ)
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hAlpha : |RationalCornerCut.alpha vertex incoming outgoing x H - RationalCornerCut.alpha vertex incoming outgoing y H| ≤ A)
    (i : Fin D) (hDirections : |incoming i + outgoing i| ≤ C) :
    |RationalCornerCut.cutPoint vertex incoming outgoing x H i - RationalCornerCut.cutPoint vertex incoming outgoing y H i| ≤ H * A * C := by
  have hIdentity : RationalCornerCut.cutPoint vertex incoming outgoing x H i - RationalCornerCut.cutPoint vertex incoming outgoing y H i =
      -H * (RationalCornerCut.alpha vertex incoming outgoing x H - RationalCornerCut.alpha vertex incoming outgoing y H) *
        (incoming i + outgoing i) := by dsimp [RationalCornerCut.cutPoint]; ring
  rw [hIdentity, abs_mul, abs_mul, abs_neg, abs_of_nonneg hH]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hAlpha hH) hDirections (abs_nonneg _) (mul_nonneg hH hA)

end GenericCornerBounds
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
