import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineEntranceField
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineTubeProxy
import Mathlib.Tactic

/-!
# A rational nonvanishing lower-boundary patch for the source entrance

The upward entrance's radial three-shell profile has a negative-height
outer default. Near the lower cube face, a nonnegative inward radial term
and a positive height term correct that boundary direction. Their cutoff
is zero above height 1/4, well before the graph at height 3/4. The explicit
scalar estimate below proves that the patch cannot create a zero, with
inverse-polynomial gap 1/(8(V+1)). No real normalization, root operation,
or existence oracle is part of the patch.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace EntranceBoundaryPatch

open ThreeShellField

/-- Radial and height coefficients of the unchanged vertical profile. -/
def radialCoefficient (q : ℚ) : ℚ :=
  if q ≤ 1 then q else if q ≤ 4 then (4 - q) / 3 else 0

def heightCoefficient (V q : ℚ) : ℚ :=
  if q ≤ 1 then (1 - q) * V
  else if q ≤ 4 then -((q - 1) / 3) * V
  else if q ≤ 9 then -((9 - q) / 5) * V - (q - 4) / 10
  else -1 / 2

/-- The inverse-polynomial displacement gap of the lower patch. -/
def gap (V : ℚ) : ℚ := 1 / (8 * (V + 1))

theorem radialCoefficient_nonnegative (q : ℚ) (hq : 0 ≤ q) : 0 ≤ radialCoefficient q := by
  unfold radialCoefficient
  split_ifs <;> linarith

theorem gap_positive (V : ℚ) (hV : 1 / 2 ≤ V) : 0 < gap V := by
  unfold gap
  positivity

theorem gap_le_eighth (V : ℚ) (hV : 1 / 2 ≤ V) : gap V ≤ 1 / 8 := by
  unfold gap
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

theorem gap_height_bound (V : ℚ) (hV : 1 / 2 ≤ V) : gap V * (V + 1 / 2) ≤ 1 / 8 := by
  have hDen : 8 * (V + 1) ≠ 0 := by positivity
  have hIdentity : gap V * (V + 1) = 1 / 8 := by
    unfold gap
    field_simp [hDen] <;> ring
  have h := mul_le_mul_of_nonneg_left (by linarith : V + 1 / 2 ≤ V + 1) (gap_positive V hV).le
  exact h.trans hIdentity.le

/-- The vertical profile's height never falls below its negative tangent
height; its default is smaller in magnitude because V≥1/2. -/
theorem heightCoefficient_lower (V q : ℚ) (hV : 1 / 2 ≤ V) (hq : 0 ≤ q) :
    -V ≤ heightCoefficient V q := by
  unfold heightCoefficient
  split_ifs with hOne hFour hNine
  · have hp : 0 ≤ (1 - q) * V := mul_nonneg (by linarith) (by linarith)
    linarith
  · have hp : 0 ≤ (4 - q) * V := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hp : 0 ≤ (q - 4) * (V - 1 / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · linarith

/-- In the far radial cases the original height is already at most
−1/4. This is the part protected by the added radial component if the
height correction passes through zero. -/
theorem heightCoefficient_far (V q : ℚ) (hV : 1 / 2 ≤ V) (hq : 5 / 2 < q) :
    heightCoefficient V q ≤ -1 / 4 := by
  have hNotOne : ¬ q ≤ 1 := by linarith
  unfold heightCoefficient
  rw [if_neg hNotOne]
  split_ifs with hFour hNine
  · have hp : 0 ≤ (q - 5 / 2) * V := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have hp : 0 ≤ (9 - q) * (V - 1 / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · norm_num

/-- Scalar squared-length estimate of the actual patched cylindrical
profile. The proof treats low-radius forward flow, the radial shell, and
the far negative-height region; the cutoff β is arbitrary in [0,1]. -/
theorem scalar_gap (V q β : ℚ) (hV : 1 / 2 ≤ V) (hq : 0 ≤ q)
    (hβ : 0 ≤ β) :
    gap V ^ 2 ≤ (radialCoefficient q + β) ^ 2 * q +
      (heightCoefficient V q + β * (V + 1 / 2)) ^ 2 := by
  have hgPos := gap_positive V hV
  have hg := gap_le_eighth V hV
  have hgSquare : gap V ^ 2 ≤ 1 / 64 := by nlinarith
  have hRadial := radialCoefficient_nonnegative q hq
  have hRadialSquare : 0 ≤ (radialCoefficient q + β) ^ 2 * q := mul_nonneg (sq_nonneg _) hq
  have hHeightSquare := sq_nonneg (heightCoefficient V q + β * (V + 1 / 2))
  have hCorrection : 0 ≤ β * (V + 1 / 2) := mul_nonneg hβ (by linarith)
  by_cases hSmall : q ≤ 1 / 2
  · have hB : 1 / 4 ≤ heightCoefficient V q := by
      have hProduct := mul_le_mul (show (1 : ℚ) / 2 ≤ 1 - q by linarith) hV
        (by norm_num : (0 : ℚ) ≤ 1 / 2) (by linarith : 0 ≤ 1 - q)
      simp only [heightCoefficient, if_pos (show q ≤ 1 by linarith)]
      nlinarith
    have hPatched : 1 / 4 ≤ heightCoefficient V q + β * (V + 1 / 2) := by linarith
    nlinarith
  · by_cases hMiddle : q ≤ 5 / 2
    · have hA : 1 / 2 ≤ radialCoefficient q := by
        unfold radialCoefficient
        split_ifs with hOne hFour <;> linarith
      have hSquare : 1 / 4 ≤ (radialCoefficient q + β) ^ 2 := by nlinarith
      have hProduct := mul_le_mul hSquare (show (1 : ℚ) / 2 ≤ q by linarith)
        (by norm_num : (0 : ℚ) ≤ 1 / 2) (sq_nonneg (radialCoefficient q + β))
      nlinarith
    · have hFar := heightCoefficient_far V q hV (lt_of_not_ge hMiddle)
      by_cases hCutoff : β ≤ gap V
      · have hβBound : β * (V + 1 / 2) ≤ 1 / 8 :=
          (mul_le_mul_of_nonneg_right hCutoff (by linarith)).trans (gap_height_bound V hV)
        have hPatched : heightCoefficient V q + β * (V + 1 / 2) ≤ -1 / 8 := by linarith
        nlinarith
      · have hA : gap V ≤ radialCoefficient q + β := by linarith
        have hSquare : gap V ^ 2 ≤ (radialCoefficient q + β) ^ 2 := by nlinarith
        have hProduct : (radialCoefficient q + β) ^ 2 ≤ (radialCoefficient q + β) ^ 2 * q := by
          have hp := mul_le_mul_of_nonneg_left (show (1 : ℚ) ≤ q by linarith) (sq_nonneg (radialCoefficient q + β))
          simpa only [mul_one] using hp
        linarith

/-- The vertical shell profile is exactly cylindrical in its radial
normal and its fixed unit height vector. -/
theorem profile_eq_cylindrical {D : ℕ} (V h : ℚ) (normal e : Fin D → ℚ) :
    profile (scaled V e) normal (scaled (-1 / 2) e) h =
      blend (radialCoefficient (radiusParameter normal h)) (normalDirection normal h)
        (heightCoefficient V (radiusParameter normal h)) e := by
  funext i
  by_cases h1 : radiusParameter normal h ≤ 1 <;> by_cases h4 : radiusParameter normal h ≤ 4 <;>
    by_cases h9 : radiusParameter normal h ≤ 9 <;>
    simp [profile, radialCoefficient, heightCoefficient, h1, h4, h9, blend, scaled] <;> ring

/-- Actual rational patch, with a nonnegative radial addition and a
positive-height correction. -/
def patched {D : ℕ} (V h β : ℚ) (normal e : Fin D → ℚ) : Fin D → ℚ :=
  blend (radialCoefficient (radiusParameter normal h) + β) (normalDirection normal h)
    (heightCoefficient V (radiusParameter normal h) + β * (V + 1 / 2)) e

/-- The patch has an inverse-polynomial squared displacement everywhere.
Only β≥0 is needed; its upper bound is used for coordinate budgets later. -/
theorem patched_squareNorm_lower {D : ℕ} (V h β : ℚ) (normal e : Fin D → ℚ)
    (hV : 1 / 2 ≤ V) (hβ : 0 ≤ β)
    (hUnit : squareNorm e = 1) (hOrthogonal : dot normal e = 0) :
    gap V ^ 2 ≤ squareNorm (patched V h β normal e) := by
  have hQ : 0 ≤ radiusParameter normal h := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  have hDot : dot (normalDirection normal h) e = 0 := by
    rw [normalDirection, dot_scaled_left, hOrthogonal, mul_zero]
  rw [patched, squareNorm_blend, hDot, hUnit, normalDirection_squareNorm]
  simpa using scalar_gap V (radiusParameter normal h) β hV hQ hβ

/-- Above the boundary collar, no profile formula changes. -/
theorem patched_zero_cutoff {D : ℕ} (V h : ℚ) (normal e : Fin D → ℚ) :
    patched V h 0 normal e = profile (scaled V e) normal (scaled (-1 / 2) e) h := by
  rw [profile_eq_cylindrical]
  simp [patched]

/-- Literal height cutoff, supported below height 1/4. -/
def cutoff (height : ℚ) : ℚ := TubeProxy.clip (1 - 4 * height)

theorem cutoff_bounds (height : ℚ) : 0 ≤ cutoff height ∧ cutoff height ≤ 1 := TubeProxy.clip_bounds _

@[simp] theorem cutoff_bottom : cutoff 0 = 1 := by norm_num [cutoff, TubeProxy.clip]

theorem cutoff_zero_above_quarter (height : ℚ) (hHeight : 1 / 4 ≤ height) : cutoff height = 0 := by
  unfold cutoff TubeProxy.clip
  apply max_eq_left
  exact (min_le_left _ _).trans (by linarith)

/-- Unit upward-height vector in the actual enlarged cube. -/
def heightUnit (N : ℕ) : Fin (3 * N + 1) → ℚ := Fin.cases 1 (fun _ => 0)

@[simp] theorem heightUnit_squareNorm (N : ℕ) : squareNorm (heightUnit N) = 1 := by
  simp [heightUnit, squareNorm, Fin.sum_univ_succ]

def heightSpeed (N : ℕ) : ℚ := (4 / 3) * PhaseCornerField.speed N

theorem heightSpeed_lower (N : ℕ) : 1 / 2 ≤ heightSpeed N := by
  have hs : (1 : ℚ) ≤ PhaseCornerField.speed N := by
    unfold PhaseCornerField.speed
    exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)
  dsimp [heightSpeed]
  linarith

theorem velocity_eq_heightUnit (N : ℕ) : EntranceField.velocity N = scaled (heightSpeed N) (heightUnit N) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [scaled, heightUnit, heightSpeed] using EntranceField.velocity_height N
  · simp [EntranceField.velocity, scaled, EntranceField.tangent, heightUnit]

theorem default_eq_heightUnit (N : ℕ) : SegmentField.defaultVector N = scaled (-1 / 2) (heightUnit N) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [SegmentField.defaultVector, heightUnit, scaled]

/-- The vertical projection removes the height error exactly; its normal
has only the inward source-directed body coordinates. -/
theorem normal_height {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) :
    OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x 0 = 0 := by
  have hParameter : OrthogonalProjection.lineParameter (EntranceField.start source) (EntranceField.finish source) x =
      (4 / 3) * x 0 := by
    rw [OrthogonalProjection.lineParameter, EntranceField.difference_eq_tangent]
    simp [dot, EntranceField.tangent, EntranceField.start, SegmentField.flatten,
      SourceCollar.entrance, OrthogonalProjection.difference, Fin.sum_univ_succ]
    ring
  simp only [OrthogonalProjection.normal, OrthogonalProjection.difference, OrthogonalProjection.projection, OrthogonalProjection.point, hParameter]
  simp [OrthogonalProjection.difference, EntranceField.start, EntranceField.finish,
    PhaseAdjacency.vertex, SegmentField.flatten, SourceCollar.entrance]
  ring

theorem normal_height_orthogonal {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) :
    dot (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x) (heightUnit N) = 0 := by
  simp [dot, heightUnit, Fin.sum_univ_succ, normal_height]

/-- The actual lower-boundary-corrected source entrance. -/
def field {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (h : ℚ) :
    Fin (3 * N + 1) → ℚ :=
  patched (heightSpeed N) h (cutoff (x 0))
    (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x) (heightUnit N)

theorem field_squareNorm_lower {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ) (h : ℚ) :
    gap (heightSpeed N) ^ 2 ≤ squareNorm (field source x h) :=
  patched_squareNorm_lower _ _ _ _ _ (heightSpeed_lower N) (cutoff_bounds _).1
    (heightUnit_squareNorm N) (normal_height_orthogonal source x)

/-- The boundary patch is exactly absent above height 1/4, so the source
corner at height 3/4 can reuse the existing literal entrance interfaces. -/
theorem field_eq_entrance_above_quarter {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hHeight : 1 / 4 ≤ x 0) :
    field source x h = EntranceField.field source x h := by
  rw [field, cutoff_zero_above_quarter _ hHeight, patched_zero_cutoff]
  rw [EntranceField.field, velocity_eq_heightUnit, default_eq_heightUnit]

/-- On the bottom cube face, the literal corrected height points strictly
inward. The radial normal has no height component. -/
theorem field_bottom_inward {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hBottom : x 0 = 0) :
    1 / 2 ≤ field source x h 0 := by
  have hQ : 0 ≤ radiusParameter (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x) h :=
    div_nonneg (squareNorm_nonnegative _) (sq_nonneg h)
  have hLower := heightCoefficient_lower (heightSpeed N) _ (heightSpeed_lower N) hQ
  simp only [field, patched, blend, normalDirection, scaled, normal_height, mul_zero,
    add_zero, hBottom, cutoff_bottom, heightUnit, Fin.cases_zero, one_mul]
  linarith

/-- Every body coordinate of the vertical projection normal is the
literal source-directed error, independent of query height. -/
theorem normal_body {N : ℕ} (source : Fin N → Bool) (x : Fin (3 * N + 1) → ℚ)
    (block : Fin 3) (i : Fin N) :
    OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x
      (SegmentField.coordinateIndex (some (block, i))) =
      RationalTube.bit (source i) - EndpointCaps.body x block i := by
  have hs : EntranceField.start source (SegmentField.coordinateIndex (some (block,i))) = RationalTube.bit (source i) :=
    SegmentField.flatten_coordinate _ _
  have hf : EntranceField.finish source (SegmentField.coordinateIndex (some (block,i))) = RationalTube.bit (source i) :=
    SegmentField.flatten_coordinate (SourceCollar.entrance source (3/4)) (some (block,i))
  simp only [OrthogonalProjection.normal, OrthogonalProjection.difference, OrthogonalProjection.projection,
    OrthogonalProjection.point, hs, hf, sub_self, mul_zero, add_zero, EndpointCaps.body]

/-- The actual boundary patch is inward on every lower body-coordinate
face as well as on the lower height face. -/
theorem field_body_zero_inward {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h)
    (block : Fin 3) (i : Fin N) (hZero : EndpointCaps.body x block i = 0) :
    0 ≤ field source x h (SegmentField.coordinateIndex (some (block, i))) := by
  let normal := OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x
  have hQ : 0 ≤ radiusParameter normal h := div_nonneg (squareNorm_nonnegative _) (sq_nonneg h)
  have hCoefficient : 0 ≤ radialCoefficient (radiusParameter normal h) + cutoff (x 0) :=
    add_nonneg (radialCoefficient_nonnegative _ hQ) (cutoff_bounds _).1
  have hBit : 0 ≤ RationalTube.bit (source i) := by cases source i <;> norm_num [RationalTube.bit]
  have unit : heightUnit N (SegmentField.coordinateIndex (some (block,i))) = 0 := by simp [heightUnit, SegmentField.coordinateIndex]
  simp only [field, patched, blend, unit, mul_zero, add_zero, normalDirection, scaled, normal_body, hZero, sub_zero]
  exact mul_nonneg hCoefficient (mul_nonneg (by positivity) hBit)

/-- The upper body-coordinate faces also point inward: the same
nonnegative radial coefficient multiplies source−query. -/
theorem field_body_one_inward {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h)
    (block : Fin 3) (i : Fin N) (hOne : EndpointCaps.body x block i = 1) :
    field source x h (SegmentField.coordinateIndex (some (block, i))) ≤ 0 := by
  let normal := OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x
  have hQ : 0 ≤ radiusParameter normal h := div_nonneg (squareNorm_nonnegative _) (sq_nonneg h)
  have hCoefficient : 0 ≤ radialCoefficient (radiusParameter normal h) + cutoff (x 0) :=
    add_nonneg (radialCoefficient_nonnegative _ hQ) (cutoff_bounds _).1
  have hBit : RationalTube.bit (source i) - 1 ≤ 0 := by cases source i <;> norm_num [RationalTube.bit]
  have unit : heightUnit N (SegmentField.coordinateIndex (some (block,i))) = 0 := by simp [heightUnit, SegmentField.coordinateIndex]
  simp only [field, patched, blend, unit, mul_zero, add_zero, normalDirection, scaled, normal_body, hOne]
  exact mul_nonpos_of_nonneg_of_nonpos hCoefficient (mul_nonpos_of_nonneg_of_nonpos (by positivity) hBit)

/-- The polynomial coordinate tolerance used downstream can exclude the
entire corrected entrance region directly from its explicit squared gap. -/
theorem field_not_approx_zero {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h ε : ℚ) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < gap (heightSpeed N) ^ 2) :
    ¬ ∀ i, |field source x h i| ≤ ε := by
  intro hSmall
  have hUpper := squareNorm_le_coordinate_bound (field source x h) ε hε hSmall
  have hLower := field_squareNorm_lower source x h
  linarith

end EntranceBoundaryPatch
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
