import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSegmentField
import Mathlib.Tactic

/-!
# Rational corner cutting with an exactly orthogonal normal

This is the corner-cut construction of Rubinstein, arXiv:1606.04550,
§3.2, equation (2), in rational coordinates. Dividing each incoming/outgoing
vector by its squared length avoids unit-vector square roots. The two
relative projection parameters determine an explicit rational mixture.
The resulting normal is exactly orthogonal to that mixture, and the
interface values agree with the respective straight-segment formulas.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalCornerCut

open ThreeShellField
open scoped BigOperators

/-- Relative incoming/outgoing parameter measured from the common vertex. -/
def relativeParameter {D : ℕ} (vertex vector x : Fin D → ℚ) : ℚ :=
  dot vector (OrthogonalProjection.difference vertex x) / squareNorm vector

/-- Nonnegative offsets delimit the corner wedge. -/
def incomingOffset {D : ℕ} (vertex incoming x : Fin D → ℚ) (H : ℚ) : ℚ :=
  relativeParameter vertex incoming x + H

def outgoingOffset {D : ℕ} (vertex outgoing x : Fin D → ℚ) (H : ℚ) : ℚ :=
  H - relativeParameter vertex outgoing x

/-- Exact mixture parameter. A later geometric guard confines the formula
to the positive-denominator part of the wedge. -/
def alpha {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : ℚ :=
  outgoingOffset vertex outgoing x H /
    (incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H)

/-- Point on the straight shortcut between the two cut locations. -/
def cutPoint {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : Fin D → ℚ :=
  let a := alpha vertex incoming outgoing x H
  fun i => vertex i - H * a * incoming i + H * (1 - a) * outgoing i

def normal {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) : Fin D → ℚ :=
  OrthogonalProjection.difference x (cutPoint vertex incoming outgoing x H)

/-- Dual-squared-length tangent mixture. The global rational speed factor
may be chosen uniformly from a polynomial dimension bound. -/
def velocity {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H speed : ℚ) : Fin D → ℚ :=
  let a := alpha vertex incoming outgoing x H
  blend (speed * a / squareNorm incoming) incoming
    (speed * (1 - a) / squareNorm outgoing) outgoing

/-- Positivity of both offsets gives a genuine convex parameter. -/
theorem alpha_bounds {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ)
    (hIn : 0 ≤ incomingOffset vertex incoming x H)
    (hOut : 0 ≤ outgoingOffset vertex outgoing x H)
    (hPositive : 0 < incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H) :
    0 ≤ alpha vertex incoming outgoing x H ∧ alpha vertex incoming outgoing x H ≤ 1 := by
  constructor
  · exact div_nonneg hOut hPositive.le
  · apply (div_le_iff₀ hPositive).mpr
    change outgoingOffset vertex outgoing x H ≤ 1 * _
    linarith

/-- The parameter was chosen precisely to balance these two wedge offsets. -/
theorem alpha_balance {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ)
    (hDen : incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H ≠ 0) :
    alpha vertex incoming outgoing x H * incomingOffset vertex incoming x H =
      (1 - alpha vertex incoming outgoing x H) * outgoingOffset vertex outgoing x H := by
  unfold alpha
  field_simp [hDen]
  ring

/-- Dotting the actual corner normal against any vector has an explicit
three-term expansion. -/
theorem dot_normal {D : ℕ} (vertex incoming outgoing x v : Fin D → ℚ) (H : ℚ) :
    dot v (normal vertex incoming outgoing x H) =
      -dot v (OrthogonalProjection.difference vertex x) -
        H * alpha vertex incoming outgoing x H * dot v incoming +
        H * (1 - alpha vertex incoming outgoing x H) * dot v outgoing := by
  unfold dot normal cutPoint OrthogonalProjection.difference
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Dot product of a two-vector linear combination with a third vector. -/
theorem dot_blend_left {D : ℕ} (a b : ℚ) (v w n : Fin D → ℚ) :
    dot (blend a v b w) n = a * dot v n + b * dot w n := by
  unfold dot blend
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The computed corner normal is exactly perpendicular to the computed
flow. This replaces an assumed corner projection adapter by its formula. -/
theorem normal_orthogonal {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ)
    (H speed : ℚ) (hIncoming : 0 < squareNorm incoming) (hOutgoing : 0 < squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hDen : incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H ≠ 0) :
    dot (velocity vertex incoming outgoing x H speed) (normal vertex incoming outgoing x H) = 0 := by
  let a := alpha vertex incoming outgoing x H
  let p := relativeParameter vertex incoming x
  let q := relativeParameter vertex outgoing x
  let A := squareNorm incoming
  let B := squareNorm outgoing
  have hA : A ≠ 0 := ne_of_gt hIncoming
  have hB : B ≠ 0 := ne_of_gt hOutgoing
  have hDotIn : dot incoming (OrthogonalProjection.difference vertex x) = p * A := by
    dsimp [p, relativeParameter, A]
    rw [div_mul_cancel₀ _ hA]
  have hDotOut : dot outgoing (OrthogonalProjection.difference vertex x) = q * B := by
    dsimp [q, relativeParameter, B]
    rw [div_mul_cancel₀ _ hB]
  have hBalance : a * (p + H) = (1 - a) * (H - q) := alpha_balance _ _ _ _ H hDen
  have hNormalIn : dot incoming (normal vertex incoming outgoing x H) = -p * A - H * a * A := by
    rw [dot_normal, hDotIn, OrthogonalProjection.dot_self, hOrthogonal]
    dsimp [a, A]
    ring
  have hNormalOut : dot outgoing (normal vertex incoming outgoing x H) = -q * B + H * (1 - a) * B := by
    rw [dot_normal, hDotOut, dot_comm outgoing incoming, hOrthogonal,
      OrthogonalProjection.dot_self]
    dsimp [a, B]
    ring
  rw [velocity, dot_blend_left, hNormalIn, hNormalOut]
  change speed * a / A * (-p * A - H * a * A) +
    speed * (1 - a) / B * (-q * B + H * (1 - a) * B) = 0
  have hCancel : speed * a / A * (-p * A - H * a * A) +
      speed * (1 - a) / B * (-q * B + H * (1 - a) * B) =
      speed * (-a * (p + H) + (1 - a) * (H - q)) := by
    field_simp [hA, hB]
    ring
  rw [hCancel, ← hBalance]
  ring

/-- On the incoming cut hyperplane the shortcut point and velocity are
exactly the straight incoming segment values. -/
theorem incoming_interface {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ)
    (H speed : ℚ) (hIn : incomingOffset vertex incoming x H = 0)
    (hOut : outgoingOffset vertex outgoing x H ≠ 0) :
    cutPoint vertex incoming outgoing x H = (fun i => vertex i - H * incoming i) ∧
      velocity vertex incoming outgoing x H speed = scaled (speed / squareNorm incoming) incoming := by
  have hA : alpha vertex incoming outgoing x H = 1 := by simp [alpha, hIn, hOut]
  constructor <;> funext i <;> simp [cutPoint, velocity, blend, scaled, hA]

/-- The outgoing interface is exact as well, including the normalization
which will be reused by the adjoining straight-segment field. -/
theorem outgoing_interface {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ)
    (H speed : ℚ) (hOut : outgoingOffset vertex outgoing x H = 0)
    (hIn : incomingOffset vertex incoming x H ≠ 0) :
    cutPoint vertex incoming outgoing x H = (fun i => vertex i + H * outgoing i) ∧
      velocity vertex incoming outgoing x H speed = scaled (speed / squareNorm outgoing) outgoing := by
  have hA : alpha vertex incoming outgoing x H = 0 := by simp [alpha, hOut, hIn]
  constructor <;> funext i <;> simp [cutPoint, velocity, blend, scaled, hA]

/-- A rational Cauchy identity for the dual-length velocity mixture.
It supplies the nonzero lower bound without square roots or unit vectors. -/
theorem velocity_cauchy_identity {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ)
    (H speed : ℚ) (hIncoming : squareNorm incoming ≠ 0) (hOutgoing : squareNorm outgoing ≠ 0)
    (hOrthogonal : dot incoming outgoing = 0) :
    squareNorm (velocity vertex incoming outgoing x H speed) *
        (squareNorm incoming + squareNorm outgoing) - speed ^ 2 =
      squareNorm incoming * squareNorm outgoing *
        (speed * (alpha vertex incoming outgoing x H / squareNorm incoming -
          (1 - alpha vertex incoming outgoing x H) / squareNorm outgoing)) ^ 2 := by
  rw [velocity, squareNorm_blend, hOrthogonal]
  field_simp [hIncoming, hOutgoing]
  ring

/-- Taking one uniform speed at least the sum of the two squared tangent
lengths gives a quarter-square-length corner velocity. -/
theorem velocity_squareNorm_lower {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ)
    (H speed : ℚ) (hIncoming : 0 < squareNorm incoming) (hOutgoing : 0 < squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hSpeed : squareNorm incoming + squareNorm outgoing ≤ speed) (hQuarter : 1 / 4 ≤ speed) :
    1 / 4 ≤ squareNorm (velocity vertex incoming outgoing x H speed) := by
  have hIdentity := velocity_cauchy_identity vertex incoming outgoing x H speed
    (ne_of_gt hIncoming) (ne_of_gt hOutgoing) hOrthogonal
  have hSquare : 0 ≤ squareNorm incoming * squareNorm outgoing *
      (speed * (alpha vertex incoming outgoing x H / squareNorm incoming -
        (1 - alpha vertex incoming outgoing x H) / squareNorm outgoing)) ^ 2 :=
    mul_nonneg (mul_nonneg hIncoming.le hOutgoing.le) (sq_nonneg _)
  have hPositive : 0 < squareNorm incoming + squareNorm outgoing := by linarith
  have hSpeedPositive : 0 < speed := by linarith
  have hProduct : speed * (squareNorm incoming + squareNorm outgoing) ≤ speed ^ 2 := by
    nlinarith
  have hLower : speed ≤ squareNorm (velocity vertex incoming outgoing x H speed) := by
    nlinarith
  exact hQuarter.trans hLower

/-- A fixed default direction orthogonal to both route vectors is also
orthogonal to their explicit corner velocity. -/
theorem default_orthogonal {D : ℕ} (vertex incoming outgoing x default : Fin D → ℚ)
    (H speed : ℚ) (hIn : dot incoming default = 0) (hOut : dot outgoing default = 0) :
    dot (velocity vertex incoming outgoing x H speed) default = 0 := by
  rw [velocity, dot_blend_left, hIn, hOut]
  ring

/-- The corner-cut shell profile has the same uniform displacement bound
as an interior segment, with every normal/velocity premise now explicit. -/
theorem corner_profile_squareNorm_lower {D : ℕ}
    (vertex incoming outgoing x default : Fin D → ℚ) (H h speed : ℚ)
    (hShell : 0 < h) (hIncoming : 0 < squareNorm incoming) (hOutgoing : 0 < squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hDen : incomingOffset vertex incoming x H + outgoingOffset vertex outgoing x H ≠ 0)
    (hSpeed : squareNorm incoming + squareNorm outgoing ≤ speed) (hQuarter : 1 / 4 ≤ speed)
    (hDefault : 1 / 4 ≤ squareNorm default)
    (hInDefault : dot incoming default = 0) (hOutDefault : dot outgoing default = 0) :
    1 / 16 ≤ squareNorm (ThreeShellField.profile
      (velocity vertex incoming outgoing x H speed) (normal vertex incoming outgoing x H) default h) := by
  apply ThreeShellField.profile_squareNorm_lower _ _ _ h hShell
  · exact velocity_squareNorm_lower vertex incoming outgoing x H speed hIncoming hOutgoing
      hOrthogonal hSpeed hQuarter
  · exact hDefault
  · exact normal_orthogonal vertex incoming outgoing x H speed hIncoming hOutgoing hOrthogonal hDen
  · exact default_orthogonal vertex incoming outgoing x default H speed hInDefault hOutDefault

end RationalCornerCut
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
