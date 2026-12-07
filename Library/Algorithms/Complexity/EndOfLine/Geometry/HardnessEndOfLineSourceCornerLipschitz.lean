import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGenericCornerBounds
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineStraightCapLipschitz
import Mathlib.Tactic

/-!
# Explicit Lipschitz estimates for the actual vertical source corner

The vertical incoming parameter has slope 4/3, below the same 2δ budget
as a binary graph phase. Its normalized direction coordinates are also
bounded by two. The shared rational quotient and velocity proofs therefore
apply unchanged. A conservative sum-direction bound of two gives shortcut
normal error 25δ, and the actual full profile inherits an explicit
polynomial constant.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SourceCornerLipschitz

open ThreeShellField

/-- The actual vertical incoming offset is 2-Lipschitz. -/
theorem incomingOffset_close {N : ℕ} (source : Fin N → Bool)
    (x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) :
    |RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H -
      RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) y H| ≤ 2 * δ := by
  rw [RationalCornerCut.incomingOffset, RationalCornerCut.incomingOffset,
    SourcePatchedGlobalField.vertical_relativeParameter, SourcePatchedGlobalField.vertical_relativeParameter]
  have hIdentity : (4 / 3) * x 0 - 1 + H - ((4 / 3) * y 0 - 1 + H) = (4 / 3) * (x 0 - y 0) := by ring
  rw [hIdentity, abs_mul]
  norm_num
  have h := mul_le_mul_of_nonneg_left (hClose 0) (by norm_num : (0 : ℚ) ≤ 4 / 3)
  nlinarith

theorem normalized_vertical_coordinate_bound (N : ℕ) (i : Fin (3 * N + 1)) :
    |EntranceField.tangent N i / squareNorm (EntranceField.tangent N)| ≤ 2 := by
  rw [EntranceField.tangent_squareNorm]
  refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [EntranceField.tangent]

theorem vertical_coordinate_bound (N : ℕ) (i : Fin (3 * N + 1)) : |EntranceField.tangent N i| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [EntranceField.tangent]

/-- The same quantitative half-cut denominator margin holds for the
actual vertical-to-horizontal corner. -/
theorem denominator_half_lower {N : ℕ} (source target : Fin N → Bool) (hne : source ≠ target)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hNormal : squareNorm (RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) x H) ≤ 9 * h ^ 2) :
    H / 2 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H +
      RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) x H := by
  have hLower := RationalCornerGuard.denominator_lower_in_tube (EntranceField.finish source) (EntranceField.tangent N)
    (SegmentField.tangent source target .first) x H h hPositive.le
    (by rw [EntranceField.tangent_squareNorm]; norm_num)
    (SegmentField.tangent_squareNorm_lower source target hne .first)
    (EntranceField.tangent_graph_orthogonal source target .first) hNormal
  linarith

def primitiveConstant (N : ℕ) (H : ℚ) : ℚ := 25 + 48 * PhaseCornerField.speed N / H

def profileConstant (N : ℕ) (H h : ℚ) : ℚ :=
  ThreeShellBounds.polynomialLipschitzConstant (3 * N + 1) (CornerLipschitz.rawBound N h) h * primitiveConstant N H

/-- Full cross-shell estimate on the actual closed active source-corner
piece. Every primitive error, norm bound and denominator margin is proved
from the actual vertical/binary vectors, not supplied as a machine adapter. -/
theorem active_field_close {N : ℕ} (source target : Fin N → Bool) (hne : source ≠ target)
    (x y : Fin (3 * N + 1) → ℚ) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ)
    (hInX : 0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) x H)
    (hOutX : 0 ≤ RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) x H)
    (hInY : 0 ≤ RationalCornerCut.incomingOffset (EntranceField.finish source) (EntranceField.tangent N) y H)
    (hOutY : 0 ≤ RationalCornerCut.outgoingOffset (EntranceField.finish source) (SegmentField.tangent source target .first) y H)
    (hNormalX : squareNorm (RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) x H) ≤ 9 * h ^ 2)
    (hNormalY : squareNorm (RationalCornerCut.normal (EntranceField.finish source) (EntranceField.tangent N)
      (SegmentField.tangent source target .first) y H) ≤ 9 * h ^ 2)
    (i : Fin (3 * N + 1)) :
    |EntranceField.corner source target x H h i - EntranceField.corner source target y H h i| ≤ profileConstant N H h * δ := by
  let vertex := EntranceField.finish source
  let incoming := EntranceField.tangent N
  let outgoing := SegmentField.tangent source target .first
  let vx := RationalCornerCut.velocity vertex incoming outgoing x H (PhaseCornerField.speed N)
  let vy := RationalCornerCut.velocity vertex incoming outgoing y H (PhaseCornerField.speed N)
  let nx := RationalCornerCut.normal vertex incoming outgoing x H
  let ny := RationalCornerCut.normal vertex incoming outgoing y H
  let B := CornerLipschitz.rawBound N h
  let K := primitiveConstant N H
  have hH : 0 < H := by linarith
  have hs : 0 ≤ PhaseCornerField.speed N := (PhaseCornerField.speed_positive N).le
  have hB : 0 ≤ B := by dsimp [B, CornerLipschitz.rawBound]; positivity
  have hK : 0 ≤ K := by dsimp [K, primitiveConstant]; positivity
  have hDenX := denominator_half_lower source target hne x H h hPositive hGap hNormalX
  have hDenY := denominator_half_lower source target hne y H h hPositive hGap hNormalY
  have hAx := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hInX hOutX (by linarith)
  have hAy := RationalCornerCut.alpha_bounds vertex incoming outgoing y H hInY hOutY (by linarith)
  have hAlpha := GenericCornerBounds.alpha_close vertex incoming outgoing x y H δ hH hδ hDenX hDenY
    (incomingOffset_close source x y H δ hδ hClose)
    (CornerLipschitz.outgoingOffset_close source target hne .first vertex x y H δ hClose)
    (by rw [abs_of_nonneg hAy.1]; exact hAy.2)
  have hDirection : ∀ j, |incoming j + outgoing j| ≤ 2 := by
    intro j
    exact (abs_add_le _ _).trans (by linarith [vertical_coordinate_bound N j,
      PhaseCornerField.tangent_coordinate_bound source target .first j])
  have hCut : ∀ j, |RationalCornerCut.cutPoint vertex incoming outgoing x H j -
      RationalCornerCut.cutPoint vertex incoming outgoing y H j| ≤ 24 * δ := by
    intro j
    have h := GenericCornerBounds.cutPoint_close vertex incoming outgoing x y H (12 * δ / H) 2
      hH.le (by positivity) hAlpha j (hDirection j)
    have hEq : H * (12 * δ / H) * 2 = 24 * δ := by field_simp [ne_of_gt hH]; ring
    simpa only [hEq] using h
  have hNClose : ∀ j, |nx j - ny j| ≤ K * δ := by
    intro j
    have hIdentity : nx j - ny j =
        (RationalCornerCut.cutPoint vertex incoming outgoing x H j - RationalCornerCut.cutPoint vertex incoming outgoing y H j) - (x j - y j) := by
      dsimp [nx, ny, RationalCornerCut.normal, OrthogonalProjection.difference]
      ring
    rw [hIdentity]
    have h := (abs_sub _ _).trans (add_le_add (hCut j) (hClose j))
    have hExtra : 0 ≤ (48 * PhaseCornerField.speed N / H) * δ := by positivity
    dsimp [K, primitiveConstant]
    nlinarith
  have hVClose : ∀ j, |vx j - vy j| ≤ K * δ := by
    intro j
    have h := GenericCornerBounds.velocity_close vertex incoming outgoing x y H (PhaseCornerField.speed N)
      (12 * δ / H) hs (by positivity) hAlpha j (normalized_vertical_coordinate_bound N j)
      (CornerLipschitz.normalized_tangent_coordinate_bound source target hne .first j)
    have hRight : 4 * PhaseCornerField.speed N * (12 * δ / H) = (48 * PhaseCornerField.speed N / H) * δ := by ring
    rw [hRight] at h
    dsimp [K, primitiveConstant]
    nlinarith
  have hVx : ∀ j, |vx j| ≤ B := by
    intro j
    have h := GenericCornerBounds.velocity_coordinate vertex incoming outgoing x H (PhaseCornerField.speed N) hs hAx j
      (normalized_vertical_coordinate_bound N j) (CornerLipschitz.normalized_tangent_coordinate_bound source target hne .first j)
    dsimp [B, CornerLipschitz.rawBound]
    linarith
  have hVy : ∀ j, |vy j| ≤ B := by
    intro j
    have h := GenericCornerBounds.velocity_coordinate vertex incoming outgoing y H (PhaseCornerField.speed N) hs hAy j
      (normalized_vertical_coordinate_bound N j) (CornerLipschitz.normalized_tangent_coordinate_bound source target hne .first j)
    dsimp [B, CornerLipschitz.rawBound]
    linarith
  have hNx : ∀ j, |nx j| ≤ B := by
    intro j
    have h := EndpointCaps.normal_coordinate_bound nx h hPositive.le hNormalX j
    dsimp [B, CornerLipschitz.rawBound]
    linarith
  have hNy : ∀ j, |ny j| ≤ B := by
    intro j
    have h := EndpointCaps.normal_coordinate_bound ny h hPositive.le hNormalY j
    dsimp [B, CornerLipschitz.rawBound]
    linarith
  have hE : ∀ j, |SegmentField.defaultVector N j| ≤ B := by
    intro j
    have h := StraightCapLipschitz.default_coordinate_bound N j
    dsimp [B, CornerLipschitz.rawBound, StraightCapLipschitz.rawBound] at h ⊢
    linarith
  have hProfile := ThreeShellBounds.profile_close_polynomial vx nx (SegmentField.defaultVector N)
    vy ny (SegmentField.defaultVector N) B h (K * δ) hB hPositive (mul_nonneg hK hδ)
    hVx hNx hE hVy hNy hE hVClose hNClose (by intro j; simp; exact mul_nonneg hK hδ) i
  have hIncoming : 1 / 4 ≤ squareNorm incoming := by rw [EntranceField.tangent_squareNorm]; norm_num
  have hOutgoing := SegmentField.tangent_squareNorm_lower source target hne .first
  have hOrthogonal := EntranceField.tangent_graph_orthogonal source target .first
  unfold EntranceField.corner
  rw [RationalCornerGuard.field_eq_profile _ _ _ x _ H h _ hPositive hGap hIncoming hOutgoing hOrthogonal,
    RationalCornerGuard.field_eq_profile _ _ _ y _ H h _ hPositive hGap hIncoming hOutgoing hOrthogonal]
  dsimp [profileConstant, B, K, vx, vy, nx, ny, vertex, incoming, outgoing] at hProfile ⊢
  simpa only [mul_assoc] using hProfile

end SourceCornerLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
