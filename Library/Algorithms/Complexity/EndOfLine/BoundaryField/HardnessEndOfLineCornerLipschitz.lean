import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineParameterEstimates
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellProfileBounds
import Mathlib.Tactic

/-!
# Explicit primitive Lipschitz estimates of the actual rational corner

The corner denominator is at least H−12h≥H/2 in the actual active tube.
Its two affine offsets are 2-Lipschitz, giving an explicit alpha bound
12δ/H. The actual shortcut normal is then 13-Lipschitz, and its uniformly
normalized velocity has bound 48*speed/H. These estimates apply to the
literal formulas used by the field evaluator and feed the shared global
cross-shell profile estimate; no rational-function smoothness theorem is
assumed.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace CornerLipschitz

open ThreeShellField

/-- Generic quotient identity with one already-bounded ratio. -/
theorem quotient_difference_identity (a b d e : ℚ) (hd : d ≠ 0) (he : e ≠ 0) :
    (a / d - b / e) * d = (a - b) - (b / e) * (d - e) := by
  field_simp [hd, he]
  ring

/-- Two fixed-route affine offsets have the same 2δ error budget. -/
theorem incomingOffset_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (vertex x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hClose : ∀ i, |x i - y i| ≤ δ) :
    |RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H -
      RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H| ≤ 2 * δ := by
  have hIdentity : RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H -
      RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H =
      RationalCornerCut.relativeParameter y (SegmentField.tangent u v phase) x := by
    unfold RationalCornerCut.incomingOffset RationalCornerCut.relativeParameter
    rw [show dot (SegmentField.tangent u v phase) (OrthogonalProjection.difference vertex x) /
        squareNorm (SegmentField.tangent u v phase) + H -
        (dot (SegmentField.tangent u v phase) (OrthogonalProjection.difference vertex y) /
          squareNorm (SegmentField.tangent u v phase) + H) =
        (dot (SegmentField.tangent u v phase) (OrthogonalProjection.difference vertex x) -
          dot (SegmentField.tangent u v phase) (OrthogonalProjection.difference vertex y)) /
            squareNorm (SegmentField.tangent u v phase) by ring]
    congr 1
    simp only [dot, OrthogonalProjection.difference, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hIdentity]
  exact ParameterEstimates.relativeParameter_abs_le u v hne phase y x δ hClose

theorem outgoingOffset_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (vertex x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hClose : ∀ i, |x i - y i| ≤ δ) :
    |RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u v phase) x H -
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u v phase) y H| ≤ 2 * δ := by
  have h := incomingOffset_close u v hne phase vertex x y H δ hClose
  have hEq : RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u v phase) x H -
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u v phase) y H =
      -(RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H -
        RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H) := by
    unfold RationalCornerCut.outgoingOffset RationalCornerCut.incomingOffset
    ring
  rw [hEq, abs_neg]
  exact h

/-- The actual active tube gives the quantitative nonzero denominator,
not merely the positivity needed to interpret division. -/
theorem denominator_half_lower {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hNormal : squareNorm (RationalCornerCut.normal vertex (SegmentField.tangent u v phase)
      (SegmentField.tangent u' v' phase') x H) ≤ 9 * h ^ 2) :
    H / 2 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H +
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H := by
  have hLower := RationalCornerGuard.denominator_lower_in_tube vertex (SegmentField.tangent u v phase)
    (SegmentField.tangent u' v' phase') x H h hPositive.le
    (SegmentField.tangent_squareNorm_lower u v hne phase) (SegmentField.tangent_squareNorm_lower u' v' hne' phase')
    (PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks) hNormal
  linarith

/-- Generic affine-ratio error estimate for the actual corner mixture. -/
theorem alpha_close_of_denominators {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ)
    (hDenX : H / 2 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H +
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hDenY : H / 2 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H +
      RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') y H)
    (hAlphaY : 0 ≤ RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H ∧
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H ≤ 1) :
    |RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H| ≤ 12 * δ / H := by
  let ix := RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H
  let iy := RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H
  let ox := RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H
  let oy := RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') y H
  let ax := RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H
  let ay := RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H
  have hDX : 0 < ix + ox := by dsimp [ix, ox]; linarith
  have hDY : 0 < iy + oy := by dsimp [iy, oy]; linarith
  have hI : |ix - iy| ≤ 2 * δ := incomingOffset_close u v hne phase vertex x y H δ hClose
  have hO : |ox - oy| ≤ 2 * δ := outgoingOffset_close u' v' hne' phase' vertex x y H δ hClose
  have hD : |(ix + ox) - (iy + oy)| ≤ 4 * δ := by
    have h := abs_add_le (ix - iy) (ox - oy)
    have hEq : ix - iy + (ox - oy) = ix + ox - (iy + oy) := by ring
    rw [hEq] at h
    linarith
  have hAy : |ay| ≤ 1 := by rw [abs_of_nonneg hAlphaY.1]; exact hAlphaY.2
  have hIdentity : (ax - ay) * (ix + ox) = (ox - oy) - ay * ((ix + ox) - (iy + oy)) :=
    quotient_difference_identity ox oy (ix + ox) (iy + oy) (ne_of_gt hDX) (ne_of_gt hDY)
  have hBound : |ax - ay| * (ix + ox) ≤ 6 * δ := by
    calc
      _ = |(ax - ay) * (ix + ox)| := by rw [abs_mul, abs_of_pos hDX]
      _ = |(ox - oy) - ay * ((ix + ox) - (iy + oy))| := by rw [hIdentity]
      _ ≤ |ox - oy| + |ay| * |(ix + ox) - (iy + oy)| := by simpa only [abs_mul] using abs_sub (ox - oy) (ay * ((ix + ox) - (iy + oy)))
      _ ≤ 2 * δ + 1 * (4 * δ) := add_le_add hO (mul_le_mul hAy hD (abs_nonneg _) (by norm_num))
      _ = 6 * δ := by ring
  have hLower := mul_le_mul_of_nonneg_left hDenX (abs_nonneg (ax - ay))
  change |ax - ay| ≤ 12 * δ / H
  apply (le_div_iff₀ hH).mpr
  dsimp [ix, ox] at hBound
  nlinarith

/-- Shortcut coordinate motion is at most H times alpha motion; no
unit-vector normalization or angle constant is hidden in this estimate. -/
theorem cutPoint_close_of_alpha {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (H A : ℚ) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hAlpha : |RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H| ≤ A)
    (i : Fin (3 * N + 1)) :
    |RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i -
      RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H i| ≤ H * A := by
  have hSum : |SegmentField.tangent u v phase i + SegmentField.tangent u' v' phase' i| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith [PhaseCornerField.tangent_coordinate_bound u v phase i,
      PhaseCornerField.tangent_coordinate_bound u' v' phase' i])
  have hIdentity : RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i -
      RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H i =
      -H * (RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
        RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H) *
        (SegmentField.tangent u v phase i + SegmentField.tangent u' v' phase' i) := by
    dsimp [RationalCornerCut.cutPoint]
    ring
  rw [hIdentity, abs_mul, abs_mul, abs_neg, abs_of_nonneg hH]
  have hFirst := mul_le_mul_of_nonneg_left hAlpha hH
  exact (mul_le_mul hFirst hSum (abs_nonneg _) (mul_nonneg hH hA)).trans_eq (mul_one _)

/-- Instantiating the actual alpha budget gives a 13δ normal budget. -/
theorem normal_close_of_alpha {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ)
    (hAlpha : |RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H| ≤ 12 * δ / H)
    (i : Fin (3 * N + 1)) :
    |RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i -
      RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H i| ≤ 13 * δ := by
  have hCut := cutPoint_close_of_alpha vertex u v u' v' phase phase' x y H (12 * δ / H) hH.le (by positivity) hAlpha i
  have hCancel : H * (12 * δ / H) = 12 * δ := by field_simp [ne_of_gt hH] <;> ring
  rw [hCancel] at hCut
  have hIdentity : RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i -
      RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H i =
      (RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H i -
        RationalCornerCut.cutPoint vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H i) - (x i - y i) := by
    dsimp [RationalCornerCut.normal, OrthogonalProjection.difference]
    ring
  rw [hIdentity]
  exact (abs_sub _ _).trans (by linarith [hCut, hClose i])

/-- A half-coordinate tangent divided by its quarter-square length has
coordinate magnitude at most two. -/
theorem normalized_tangent_coordinate_bound {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (i : Fin (3 * N + 1)) :
    |SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)| ≤ 2 := by
  have hA := SegmentField.tangent_squareNorm_lower u v hne phase
  have hPositive : 0 < squareNorm (SegmentField.tangent u v phase) := by linarith
  rw [abs_div, abs_of_pos hPositive]
  apply (div_le_iff₀ hPositive).mpr
  linarith [PhaseCornerField.tangent_coordinate_bound u v phase i]

/-- Every actual true-wedge corner velocity has coordinate magnitude at
most twice the one global speed. -/
theorem velocity_coordinate_bound {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H : ℚ)
    (hAlpha : 0 ≤ RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H ∧
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H ≤ 1)
    (i : Fin (3 * N + 1)) :
    |RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H
      (PhaseCornerField.speed N) i| ≤ 2 * PhaseCornerField.speed N := by
  let a := RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H
  let s := PhaseCornerField.speed N
  let tin := SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)
  let tout := SegmentField.tangent u' v' phase' i / squareNorm (SegmentField.tangent u' v' phase')
  have hs : 0 ≤ s := (PhaseCornerField.speed_positive N).le
  have hA : 0 ≤ a ∧ a ≤ 1 := hAlpha
  have hIdentity : RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H s i =
      s * (a * tin + (1 - a) * tout) := by
    dsimp [RationalCornerCut.velocity, blend, a, tin, tout]
    ring
  rw [hIdentity, abs_mul, abs_of_nonneg hs]
  have hInside : |a * tin + (1 - a) * tout| ≤ 2 := by
    calc
      _ ≤ |a| * |tin| + |1 - a| * |tout| := by simpa only [abs_mul] using abs_add_le (a * tin) ((1 - a) * tout)
      _ ≤ a * 2 + (1 - a) * 2 := by
        rw [abs_of_nonneg hA.1, abs_of_nonneg (sub_nonneg.mpr hA.2)]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (normalized_tangent_coordinate_bound u v hne phase i) hA.1)
          (mul_le_mul_of_nonneg_left (normalized_tangent_coordinate_bound u' v' hne' phase' i) (sub_nonneg.mpr hA.2))
      _ = 2 := by ring
  change s * _ ≤ 2 * s
  rw [mul_comm 2 s]
  exact mul_le_mul_of_nonneg_left hInside hs

/-- The actual velocity's only varying scalar is alpha, giving the
explicit polynomial error budget 48*speed*δ/H. -/
theorem velocity_close_of_alpha {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (H δ : ℚ) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hAlpha : |RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
      RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H| ≤ 12 * δ / H)
    (i : Fin (3 * N + 1)) :
    |RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H (PhaseCornerField.speed N) i -
      RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H (PhaseCornerField.speed N) i| ≤
      (48 * PhaseCornerField.speed N / H) * δ := by
  let s := PhaseCornerField.speed N
  let da := RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H -
    RationalCornerCut.alpha vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H
  let tin := SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)
  let tout := SegmentField.tangent u' v' phase' i / squareNorm (SegmentField.tangent u' v' phase')
  have hs : 0 ≤ s := (PhaseCornerField.speed_positive N).le
  have hDirections : |tin - tout| ≤ 4 := (abs_sub _ _).trans (by linarith [normalized_tangent_coordinate_bound u v hne phase i, normalized_tangent_coordinate_bound u' v' hne' phase' i])
  have hIdentity : RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H s i -
      RationalCornerCut.velocity vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H s i =
      s * da * (tin - tout) := by
    dsimp [RationalCornerCut.velocity, blend, da, tin, tout]
    ring
  rw [hIdentity, abs_mul, abs_mul, abs_of_nonneg hs]
  have hFirst := mul_le_mul_of_nonneg_left hAlpha hs
  have hProduct := mul_le_mul hFirst hDirections (abs_nonneg _) (mul_nonneg hs (by positivity : 0 ≤ 12 * δ / H))
  have hRight : s * (12 * δ / H) * 4 = (48 * s / H) * δ := by ring
  exact hProduct.trans_eq hRight

/-- One explicit raw-coordinate bound for the active true-wedge triples. -/
def rawBound (N : ℕ) (h : ℚ) : ℚ := 4 * PhaseCornerField.speed N + 3 * h + 4

def primitiveConstant (N : ℕ) (H : ℚ) : ℚ := 13 + 48 * PhaseCornerField.speed N / H

def profileConstant (N : ℕ) (H h : ℚ) : ℚ :=
  ThreeShellBounds.polynomialLipschitzConstant (3 * N + 1) (rawBound N h) h * primitiveConstant N H

/-- Full quantitative field estimate on the actual closed active corner
piece. Both endpoints can lie in different shell branches; the shared
profile theorem handles all shell transitions. -/
theorem active_field_close {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x y : Fin (3 * N + 1) → ℚ) (H h δ : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ)
    (hInX : 0 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) x H)
    (hOutX : 0 ≤ RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') x H)
    (hInY : 0 ≤ RationalCornerCut.incomingOffset vertex (SegmentField.tangent u v phase) y H)
    (hOutY : 0 ≤ RationalCornerCut.outgoingOffset vertex (SegmentField.tangent u' v' phase') y H)
    (hNormalX : squareNorm (RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') x H) ≤ 9 * h ^ 2)
    (hNormalY : squareNorm (RationalCornerCut.normal vertex (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') y H) ≤ 9 * h ^ 2)
    (i : Fin (3 * N + 1)) :
    |PhaseCornerField.field vertex u v u' v' phase phase' x H h i -
      PhaseCornerField.field vertex u v u' v' phase phase' y H h i| ≤ profileConstant N H h * δ := by
  let incoming := SegmentField.tangent u v phase
  let outgoing := SegmentField.tangent u' v' phase'
  let vx := RationalCornerCut.velocity vertex incoming outgoing x H (PhaseCornerField.speed N)
  let vy := RationalCornerCut.velocity vertex incoming outgoing y H (PhaseCornerField.speed N)
  let nx := RationalCornerCut.normal vertex incoming outgoing x H
  let ny := RationalCornerCut.normal vertex incoming outgoing y H
  let B := rawBound N h
  let K := primitiveConstant N H
  have hH : 0 < H := by linarith
  have hSpeed := PhaseCornerField.speed_positive N
  have hB : 0 ≤ B := by dsimp [B, rawBound]; positivity
  have hK : 0 ≤ K := by dsimp [K, primitiveConstant]; positivity
  have hDenX := denominator_half_lower vertex u v u' v' hne hne' phase phase' hBlocks x H h hPositive hGap hNormalX
  have hDenY := denominator_half_lower vertex u v u' v' hne hne' phase phase' hBlocks y H h hPositive hGap hNormalY
  have hAx := RationalCornerCut.alpha_bounds vertex incoming outgoing x H hInX hOutX (by linarith)
  have hAy := RationalCornerCut.alpha_bounds vertex incoming outgoing y H hInY hOutY (by linarith)
  have hAlpha := alpha_close_of_denominators vertex u v u' v' hne hne' phase phase' x y H δ hH hδ hClose hDenX hDenY hAy
  have hVx : ∀ j, |vx j| ≤ B := by
    intro j
    have h := velocity_coordinate_bound vertex u v u' v' hne hne' phase phase' x H hAx j
    dsimp [B, rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  have hVy : ∀ j, |vy j| ≤ B := by
    intro j
    have h := velocity_coordinate_bound vertex u v u' v' hne hne' phase phase' y H hAy j
    dsimp [B, rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  have hNx : ∀ j, |nx j| ≤ B := by
    intro j
    have h := EndpointCaps.normal_coordinate_bound nx h hPositive.le hNormalX j
    dsimp [B, rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  have hNy : ∀ j, |ny j| ≤ B := by
    intro j
    have h := EndpointCaps.normal_coordinate_bound ny h hPositive.le hNormalY j
    dsimp [B, rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  have hE : ∀ j, |SegmentField.defaultVector N j| ≤ B := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · dsimp [SegmentField.defaultVector, B, rawBound]
      have hs := PhaseCornerField.speed_positive N
      norm_num
      linarith
    · simp [SegmentField.defaultVector]
      exact hB
  have hVClose : ∀ j, |vx j - vy j| ≤ K * δ := by
    intro j
    have h := velocity_close_of_alpha vertex u v u' v' hne hne' phase phase' x y H δ hH hδ hAlpha j
    have hExtra : 0 ≤ 13 * δ := by positivity
    dsimp [K, primitiveConstant]
    nlinarith
  have hNClose : ∀ j, |nx j - ny j| ≤ K * δ := by
    intro j
    have h := normal_close_of_alpha vertex u v u' v' phase phase' x y H δ hH hδ hClose hAlpha j
    have hExtra : 0 ≤ (48 * PhaseCornerField.speed N / H) * δ := by positivity
    dsimp [K, primitiveConstant]
    nlinarith
  have hEClose : ∀ j, |SegmentField.defaultVector N j - SegmentField.defaultVector N j| ≤ K * δ := by
    intro j
    simp only [sub_self, abs_zero]
    exact mul_nonneg hK hδ
  have hProfile := ThreeShellBounds.profile_close_polynomial vx nx (SegmentField.defaultVector N)
    vy ny (SegmentField.defaultVector N) B h (K * δ) hB hPositive (mul_nonneg hK hδ)
    hVx hNx hE hVy hNy hE hVClose hNClose hEClose i
  have hIncoming : 1 / 4 ≤ squareNorm incoming := SegmentField.tangent_squareNorm_lower u v hne phase
  have hOutgoing : 1 / 4 ≤ squareNorm outgoing := SegmentField.tangent_squareNorm_lower u' v' hne' phase'
  have hOrthogonal := PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks
  unfold PhaseCornerField.field
  rw [RationalCornerGuard.field_eq_profile _ _ _ x _ H h _ hPositive hGap hIncoming hOutgoing hOrthogonal,
    RationalCornerGuard.field_eq_profile _ _ _ y _ H h _ hPositive hGap hIncoming hOutgoing hOrthogonal]
  dsimp [profileConstant, B, K, vx, vy, nx, ny, incoming, outgoing] at hProfile ⊢
  simpa only [mul_assoc] using hProfile

end CornerLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
