import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineClampedCornerEstimates
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourceCornerLipschitz
import Mathlib.Tactic

/-!
# Whole-cube bounds for literal guarded corner formulas

The clamped extension is exactly the literal corner on every query.
Bounding the outgoing affine offset gives a global alpha bound, so both
raw profile triples and their errors have explicit polynomial budgets.
The shared cross-shell theorem then proves a whole-cube estimate, without
active-shell or true-wedge assumptions. The vector-specific primitive
bounds are exactly those already proved for binary and vertical routes.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace WholeCornerLipschitz

open ThreeShellField

/-- Explicit global bounds with fixed positive cut width. -/
def alphaBound (H : ℚ) : ℚ := 2 * (H + 2) / H

def alphaConstant (H : ℚ) : ℚ := (4 + 8 * alphaBound H) / H

def rawBound (speed H : ℚ) : ℚ :=
  speed * (2 + 4 * alphaBound H) + 3 + H * (1 + 2 * alphaBound H)

def primitiveConstant (speed H : ℚ) : ℚ :=
  4 * speed * alphaConstant H + 2 * H * alphaConstant H + 1

def fieldConstant (D : ℕ) (speed H h : ℚ) : ℚ :=
  ThreeShellBounds.polynomialLipschitzConstant D (rawBound speed H) h * primitiveConstant speed H

/-- An outgoing relative parameter bounded by two gives the explicit
same all-query alpha budget at every cube point. -/
theorem alpha_bound {D : ℕ} (vertex incoming outgoing x : Fin D → ℚ) (H : ℚ) (hH : 0 < H)
    (hParameter : |RationalCornerCut.relativeParameter vertex outgoing x| ≤ 2) :
    |ClampedCornerField.alpha vertex incoming outgoing x H| ≤ alphaBound H := by
  apply ClampedCornerEstimates.alpha_bound vertex incoming outgoing x H (H + 2) hH (by linarith)
  unfold RationalCornerCut.outgoingOffset
  have h := (abs_sub H (RationalCornerCut.relativeParameter vertex outgoing x)).trans
    (add_le_add (le_refl |H|) hParameter)
  simpa only [abs_of_pos hH] using h

/-- Full literal guarded-corner comparison from already concrete vector
budgets. In particular neither endpoint needs to lie near the path. -/
theorem field_close {D : ℕ} (vertex incoming outgoing x y default : Fin D → ℚ)
    (H h speed δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hSpeed : 0 ≤ speed) (hδ : 0 ≤ δ)
    (hIncoming : 1 / 4 ≤ squareNorm incoming) (hOutgoing : 1 / 4 ≤ squareNorm outgoing)
    (hOrthogonal : dot incoming outgoing = 0)
    (hInClose : |RationalCornerCut.incomingOffset vertex incoming x H - RationalCornerCut.incomingOffset vertex incoming y H| ≤ 2 * δ)
    (hOutClose : |RationalCornerCut.outgoingOffset vertex outgoing x H - RationalCornerCut.outgoingOffset vertex outgoing y H| ≤ 2 * δ)
    (hOutX : |RationalCornerCut.relativeParameter vertex outgoing x| ≤ 2)
    (hOutY : |RationalCornerCut.relativeParameter vertex outgoing y| ≤ 2)
    (hClose : ∀ i, |x i - y i| ≤ δ)
    (hVertex : ∀ i, |vertex i| ≤ 1) (hX : ∀ i, |x i| ≤ 1) (hY : ∀ i, |y i| ≤ 1)
    (hInRaw : ∀ i, |incoming i| ≤ 1) (hOutRaw : ∀ i, |outgoing i| ≤ 1)
    (hInNormalized : ∀ i, |incoming i / squareNorm incoming| ≤ 2)
    (hOutNormalized : ∀ i, |outgoing i / squareNorm outgoing| ≤ 2)
    (hDefault : ∀ i, |default i| ≤ 1) (i : Fin D) :
    |RationalCornerGuard.field vertex incoming outgoing x default H h speed i -
      RationalCornerGuard.field vertex incoming outgoing y default H h speed i| ≤ fieldConstant D speed H h * δ := by
  let A := alphaBound H
  let Ka := alphaConstant H
  let B := rawBound speed H
  let K := primitiveConstant speed H
  let ax := ClampedCornerField.alpha vertex incoming outgoing x H
  let ay := ClampedCornerField.alpha vertex incoming outgoing y H
  let vx := ClampedCornerField.velocityAt incoming outgoing ax speed
  let vy := ClampedCornerField.velocityAt incoming outgoing ay speed
  let nx := ClampedCornerField.normalAt vertex incoming outgoing x H ax
  let ny := ClampedCornerField.normalAt vertex incoming outgoing y H ay
  have hH : 0 < H := by linarith
  have hA : 0 ≤ A := by dsimp [A, alphaBound]; positivity
  have hKa : 0 ≤ Ka := by dsimp [Ka, alphaConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B, rawBound]; positivity
  have hK : 0 ≤ K := by dsimp [K, primitiveConstant]; positivity
  have hAx : |ax| ≤ A := alpha_bound vertex incoming outgoing x H hH hOutX
  have hAy : |ay| ≤ A := alpha_bound vertex incoming outgoing y H hH hOutY
  have hAlpha : |ax - ay| ≤ Ka * δ :=
    ClampedCornerEstimates.alpha_close vertex incoming outgoing x y H A δ hH hA hδ hInClose hOutClose hAy
  have hVx : ∀ j, |vx j| ≤ B := by
    intro j
    have h := ClampedCornerEstimates.velocityAt_bound incoming outgoing ax speed A hSpeed hA hAx j
      (hInNormalized j) (hOutNormalized j)
    have hExtra : 0 ≤ H * (1 + 2 * A) := by positivity
    dsimp [B, rawBound]
    linarith
  have hVy : ∀ j, |vy j| ≤ B := by
    intro j
    have h := ClampedCornerEstimates.velocityAt_bound incoming outgoing ay speed A hSpeed hA hAy j
      (hInNormalized j) (hOutNormalized j)
    have hExtra : 0 ≤ H * (1 + 2 * A) := by positivity
    dsimp [B, rawBound]
    linarith
  have hNx : ∀ j, |nx j| ≤ B := by
    intro j
    have h := ClampedCornerEstimates.normalAt_bound vertex incoming outgoing x H ax A hH.le hA hAx j
      (hVertex j) (hX j) (hInRaw j) (hOutRaw j)
    have hExtra : 0 ≤ speed * (2 + 4 * A) := by positivity
    dsimp [B, rawBound]
    linarith
  have hNy : ∀ j, |ny j| ≤ B := by
    intro j
    have h := ClampedCornerEstimates.normalAt_bound vertex incoming outgoing y H ay A hH.le hA hAy j
      (hVertex j) (hY j) (hInRaw j) (hOutRaw j)
    have hExtra : 0 ≤ speed * (2 + 4 * A) := by positivity
    dsimp [B, rawBound]
    linarith
  have hE : ∀ j, |default j| ≤ B := by
    intro j
    have h := hDefault j
    have hExtra : 0 ≤ H * (1 + 2 * A) := by positivity
    have hExtra' : 0 ≤ speed * (2 + 4 * A) := by positivity
    dsimp [B, rawBound]
    linarith
  have hVClose : ∀ j, |vx j - vy j| ≤ K * δ := by
    intro j
    have h := ClampedCornerEstimates.velocityAt_close incoming outgoing ax ay speed (Ka * δ) hSpeed (mul_nonneg hKa hδ)
      hAlpha j (hInNormalized j) (hOutNormalized j)
    have hExtra : 0 ≤ (2 * H * Ka + 1) * δ := by positivity
    dsimp [K, primitiveConstant]
    nlinarith
  have hDirections : ∀ j, |incoming j + outgoing j| ≤ 2 := by
    intro j
    exact (abs_add_le _ _).trans (by linarith [hInRaw j, hOutRaw j])
  have hNClose : ∀ j, |nx j - ny j| ≤ K * δ := by
    intro j
    have h := ClampedCornerEstimates.normalAt_close vertex incoming outgoing x y H ax ay (Ka * δ) δ hH.le
      (mul_nonneg hKa hδ) hAlpha hClose j (hDirections j)
    have hExtra : 0 ≤ (4 * speed * Ka) * δ := by positivity
    dsimp [K, primitiveConstant]
    nlinarith
  have hEClose : ∀ j, |default j - default j| ≤ K * δ := by
    intro j
    simpa only [sub_self, abs_zero] using mul_nonneg hK hδ
  have hProfile := ThreeShellBounds.profile_close_polynomial vx nx default vy ny default B h (K * δ)
    hB hPositive (mul_nonneg hK hδ) hVx hNx hE hVy hNy hE hVClose hNClose hEClose i
  rw [ClampedCornerField.field_eq_clamped_profile vertex incoming outgoing x default H h speed hPositive hGap hIncoming hOutgoing hOrthogonal,
    ClampedCornerField.field_eq_clamped_profile vertex incoming outgoing y default H h speed hPositive hGap hIncoming hOutgoing hOrthogonal]
  dsimp [fieldConstant, ClampedCornerField.profile, B, K, vx, vy, nx, ny, ax, ay] at hProfile ⊢
  simpa only [mul_assoc] using hProfile

/-- Cube points and a cube reference vertex have coordinate error ≤1. -/
theorem cube_error {D : ℕ} (vertex x : Fin D → ℚ)
    (hv : StrongSpernerDisplacement.InUnitCube vertex) (hx : StrongSpernerDisplacement.InUnitCube x) :
    ∀ i, |x i - vertex i| ≤ 1 := by
  intro i
  rw [abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2, (hv i).1, (hv i).2]

theorem cube_abs {D : ℕ} (x : Fin D → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) : ∀ i, |x i| ≤ 1 := by
  intro i
  rw [abs_of_nonneg (hx i).1]
  exact (hx i).2

/-- Actual binary-to-binary guarded corners are globally polynomially
Lipschitz on the cube, with no active-shell or wedge premise. -/
theorem graph_corner_close {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (hv : StrongSpernerDisplacement.InUnitCube vertex)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |PhaseCornerField.field vertex u v u' v' phase phase' x H h i -
      PhaseCornerField.field vertex u v u' v' phase phase' y H h i| ≤
      fieldConstant (3 * N + 1) (PhaseCornerField.speed N) H h * δ := by
  apply field_close vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x y
    (SegmentField.defaultVector N) H h (PhaseCornerField.speed N) δ hPositive hGap (PhaseCornerField.speed_positive N).le hδ
    (SegmentField.tangent_squareNorm_lower u v hne phase) (SegmentField.tangent_squareNorm_lower u' v' hne' phase')
    (PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks)
    (CornerLipschitz.incomingOffset_close u v hne phase vertex x y H δ hClose)
    (CornerLipschitz.outgoingOffset_close u' v' hne' phase' vertex x y H δ hClose)
    (by simpa only [mul_one] using
      ParameterEstimates.relativeParameter_abs_le u' v' hne' phase' vertex x 1 (cube_error vertex x hv hx))
    (by simpa only [mul_one] using
      ParameterEstimates.relativeParameter_abs_le u' v' hne' phase' vertex y 1 (cube_error vertex y hv hy))
    hClose (cube_abs vertex hv) (cube_abs x hx) (cube_abs y hy)
    (fun j => (PhaseCornerField.tangent_coordinate_bound u v phase j).trans (by norm_num))
    (fun j => (PhaseCornerField.tangent_coordinate_bound u' v' phase' j).trans (by norm_num))
    (CornerLipschitz.normalized_tangent_coordinate_bound u v hne phase)
    (CornerLipschitz.normalized_tangent_coordinate_bound u' v' hne' phase') _ i
  intro j
  refine Fin.cases ?_ (fun k => ?_) j <;> norm_num [SegmentField.defaultVector]

/-- The literal vertical-to-horizontal source corner has the same
whole-cube constant as an ordinary graph corner. -/
theorem source_corner_close {N : ℕ} (source target : Fin N → Bool) (hne : source ≠ target)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |EntranceField.corner source target x H h i - EntranceField.corner source target y H h i| ≤
      fieldConstant (3 * N + 1) (PhaseCornerField.speed N) H h * δ := by
  have hv : StrongSpernerDisplacement.InUnitCube (EntranceField.finish source) := by
    simpa [EntranceField.finish] using StraightCapLipschitz.start_in_cube source target .first
  have hOutX := ParameterEstimates.relativeParameter_abs_le source target hne .first
    (EntranceField.finish source) x 1 (cube_error _ x hv hx)
  have hOutY := ParameterEstimates.relativeParameter_abs_le source target hne .first
    (EntranceField.finish source) y 1 (cube_error _ y hv hy)
  rw [mul_one] at hOutX hOutY
  apply field_close (EntranceField.finish source) (EntranceField.tangent N)
    (SegmentField.tangent source target .first) x y (SegmentField.defaultVector N) H h (PhaseCornerField.speed N) δ
    hPositive hGap (PhaseCornerField.speed_positive N).le hδ
    (by rw [EntranceField.tangent_squareNorm]; norm_num)
    (SegmentField.tangent_squareNorm_lower source target hne .first)
    (EntranceField.tangent_graph_orthogonal source target .first)
    (SourceCornerLipschitz.incomingOffset_close source x y H δ hδ hClose)
    (CornerLipschitz.outgoingOffset_close source target hne .first (EntranceField.finish source) x y H δ hClose)
    hOutX hOutY hClose (cube_abs _ hv) (cube_abs x hx) (cube_abs y hy)
    (SourceCornerLipschitz.vertical_coordinate_bound N)
    (fun j => (PhaseCornerField.tangent_coordinate_bound source target .first j).trans (by norm_num))
    (SourceCornerLipschitz.normalized_vertical_coordinate_bound N)
    (CornerLipschitz.normalized_tangent_coordinate_bound source target hne .first) _ i
  intro j
  refine Fin.cases ?_ (fun k => ?_) j <;> norm_num [SegmentField.defaultVector]

end WholeCornerLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
