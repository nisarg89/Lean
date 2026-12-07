import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineStraightCapLipschitz
import Mathlib.Tactic

/-!
# Explicit whole-cube Lipschitz bound for the actual lower entrance patch

The vertical normal is exactly source−query in the body coordinates and
zero in height, hence is 1-Lipschitz with coordinate bound one on the
cube. The height cutoff is 4-Lipschitz. Splitting the actual patch into
the unchanged vertical profile plus its literal radial/height correction
therefore gives an explicit polynomial bound, across all cutoff and shell
branches.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace BoundaryPatchLipschitz

open ThreeShellField

/-- The actual vertical normal is bounded by one on the entire cube. -/
theorem normal_coordinate_bound {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (index : Fin (3 * N + 1)) :
    |OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x index| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) index
  · rw [EntranceBoundaryPatch.normal_height]
    norm_num
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ :=
      congrArg Fin.succ (finProdFinEquiv.apply_symm_apply j)
    have hNormal := EntranceBoundaryPatch.normal_body source x coordinate.1 coordinate.2
    rw [hIndex] at hNormal
    rw [hNormal, abs_le]
    have hBit : 0 ≤ RationalTube.bit (source coordinate.2) ∧ RationalTube.bit (source coordinate.2) ≤ 1 := by
      cases source coordinate.2 <;> norm_num [RationalTube.bit]
    have hX := hx j.succ
    simp only [EndpointCaps.body, hIndex]
    constructor <;> linarith

/-- Its literal coordinate errors are exactly query-coordinate errors. -/
theorem normal_close {N : ℕ} (source : Fin N → Bool)
    (x y : Fin (3 * N + 1) → ℚ) (δ : ℚ) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ) (index : Fin (3 * N + 1)) :
    |OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x index -
      OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) y index| ≤ δ := by
  refine Fin.cases ?_ (fun j => ?_) index
  · simpa only [EntranceBoundaryPatch.normal_height, sub_self, abs_zero] using hδ
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    have hIndex : SegmentField.coordinateIndex (some coordinate) = j.succ :=
      congrArg Fin.succ (finProdFinEquiv.apply_symm_apply j)
    have hNx := EntranceBoundaryPatch.normal_body source x coordinate.1 coordinate.2
    have hNy := EntranceBoundaryPatch.normal_body source y coordinate.1 coordinate.2
    rw [hIndex] at hNx hNy
    rw [hNx, hNy]
    have hEq : (RationalTube.bit (source coordinate.2) - EndpointCaps.body x coordinate.1 coordinate.2) -
        (RationalTube.bit (source coordinate.2) - EndpointCaps.body y coordinate.1 coordinate.2) =
        -(x j.succ - y j.succ) := by
      simp only [EndpointCaps.body, hIndex]
      ring
    rw [hEq, abs_neg]
    exact hClose j.succ

theorem cutoff_close (a b δ : ℚ) (hδ : 0 ≤ δ) (hab : |a - b| ≤ δ) :
    |EntranceBoundaryPatch.cutoff a - EntranceBoundaryPatch.cutoff b| ≤ 4 * δ := by
  have h := TubeProxy.clip_nonexpansive (1 - 4 * a) (1 - 4 * b)
  have hEq : 1 - 4 * a - (1 - 4 * b) = -4 * (a - b) := by ring
  rw [hEq, abs_mul] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left hab (by norm_num))

theorem heightUnit_abs_le (N : ℕ) (index : Fin (3 * N + 1)) :
    |EntranceBoundaryPatch.heightUnit N index| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) index <;> simp [EntranceBoundaryPatch.heightUnit]

/-- Exact decomposition of the literal boundary patch into its old
profile and the added radial/height correction. -/
theorem field_eq_profile_plus {N : ℕ} (source : Fin N → Bool)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (i : Fin (3 * N + 1)) :
    EntranceBoundaryPatch.field source x h i = EntranceField.field source x h i +
      EntranceBoundaryPatch.cutoff (x 0) *
        (normalDirection (OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x) h i +
          (EntranceBoundaryPatch.heightSpeed N + 1 / 2) * EntranceBoundaryPatch.heightUnit N i) := by
  rw [EntranceField.field, EntranceBoundaryPatch.velocity_eq_heightUnit, EntranceBoundaryPatch.default_eq_heightUnit,
    EntranceBoundaryPatch.profile_eq_cylindrical]
  dsimp [EntranceBoundaryPatch.field, EntranceBoundaryPatch.patched, blend]
  ring

def rawBound (N : ℕ) : ℚ := StraightCapLipschitz.rawBound N

def profileConstant (N : ℕ) (h : ℚ) : ℚ :=
  ThreeShellBounds.polynomialLipschitzConstant (3 * N + 1) (rawBound N) h

def fieldConstant (N : ℕ) (h : ℚ) : ℚ :=
  profileConstant N h + 1 / h +
    4 * (rawBound N / h + EntranceBoundaryPatch.heightSpeed N + 1 / 2)

/-- The unchanged actual vertical profile has a uniform cross-shell
whole-cube estimate as well. -/
theorem entrance_close {N : ℕ} (source : Fin N → Bool)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (h δ : ℚ) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |EntranceField.field source x h i - EntranceField.field source y h i| ≤ profileConstant N h * δ := by
  have hs := PhaseCornerField.speed_positive N
  have hB : 0 ≤ rawBound N := (StraightCapLipschitz.rawBound_positive N).le
  have hV : ∀ j, |EntranceField.velocity N j| ≤ rawBound N := by
    intro j
    rw [EntranceBoundaryPatch.velocity_eq_heightUnit]
    rw [scaled, abs_mul, abs_of_nonneg (by have h := EntranceBoundaryPatch.heightSpeed_lower N; linarith)]
    have h := mul_le_mul_of_nonneg_left (heightUnit_abs_le N j)
      (show 0 ≤ EntranceBoundaryPatch.heightSpeed N by have h := EntranceBoundaryPatch.heightSpeed_lower N; linarith)
    dsimp [rawBound, StraightCapLipschitz.rawBound, EntranceBoundaryPatch.heightSpeed] at h ⊢
    nlinarith
  have hNx : ∀ j, |OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x j| ≤ rawBound N := by
    intro j
    have h := normal_coordinate_bound source x hx j
    dsimp [rawBound, StraightCapLipschitz.rawBound]
    linarith
  have hNy : ∀ j, |OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) y j| ≤ rawBound N := by
    intro j
    have h := normal_coordinate_bound source y hy j
    dsimp [rawBound, StraightCapLipschitz.rawBound]
    linarith
  exact ThreeShellBounds.profile_close_polynomial _ _ _ _ _ _ (rawBound N) h δ hB hPositive hδ
    hV hNx (StraightCapLipschitz.default_coordinate_bound N)
    hV hNy (StraightCapLipschitz.default_coordinate_bound N)
    (by intro j; simpa using hδ) (normal_close source x y δ hδ hClose) (by intro j; simpa using hδ) i

/-- The complete actual corrected entrance has an explicit polynomial
Lipschitz constant on the whole unit cube. -/
theorem field_close {N : ℕ} (source : Fin N → Bool)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (h δ : ℚ) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |EntranceBoundaryPatch.field source x h i - EntranceBoundaryPatch.field source y h i| ≤ fieldConstant N h * δ := by
  let nx := OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) x
  let ny := OrthogonalProjection.normal (EntranceField.start source) (EntranceField.finish source) y
  let bx := EntranceBoundaryPatch.cutoff (x 0)
  let by' := EntranceBoundaryPatch.cutoff (y 0)
  let W := EntranceBoundaryPatch.heightSpeed N + 1 / 2
  have hB : 0 ≤ rawBound N := (StraightCapLipschitz.rawBound_positive N).le
  have hW : 0 ≤ W := by dsimp [W]; have h := EntranceBoundaryPatch.heightSpeed_lower N; linarith
  have hβ := EntranceBoundaryPatch.cutoff_bounds (x 0)
  have hβAbs : |bx| ≤ 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  have hβClose : |bx - by'| ≤ 4 * δ := cutoff_close (x 0) (y 0) δ hδ (hClose 0)
  have hNClose := ThreeShellBounds.normalDirection_close nx ny h δ hPositive (normal_close source x y δ hδ hClose) i
  have hNyBound : ∀ j, |ny j| ≤ rawBound N := by
    intro j
    have hn := normal_coordinate_bound source y hy j
    dsimp [rawBound, StraightCapLipschitz.rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  have hNy := ThreeShellBounds.normalDirection_abs_le ny (rawBound N) h hPositive hNyBound i
  have hAdded : |normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i| ≤ rawBound N / h + W := by
    have hHeight := mul_le_mul_of_nonneg_left (heightUnit_abs_le N i) hW
    calc
      _ ≤ |normalDirection ny h i| + |W * EntranceBoundaryPatch.heightUnit N i| := abs_add_le _ _
      _ ≤ rawBound N / h + W := by rw [abs_mul, abs_of_nonneg hW]; linarith
  have hCorrection : |bx * (normalDirection nx h i + W * EntranceBoundaryPatch.heightUnit N i) -
      by' * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i)| ≤
      δ / h + (4 * δ) * (rawBound N / h + W) := by
    have hIdentity : bx * (normalDirection nx h i + W * EntranceBoundaryPatch.heightUnit N i) -
        by' * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i) =
        bx * (normalDirection nx h i - normalDirection ny h i) +
          (bx - by') * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i) := by ring
    rw [hIdentity]
    have hLeft := mul_le_mul hβAbs hNClose (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 1)
    have hRight := mul_le_mul hβClose hAdded (abs_nonneg _) (by positivity : 0 ≤ 4 * δ)
    have h := abs_add_le (bx * (normalDirection nx h i - normalDirection ny h i))
      ((bx - by') * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i))
    rw [abs_mul, abs_mul] at h
    nlinarith
  have hProfile := entrance_close source x y hx hy h δ hPositive hδ hClose i
  rw [field_eq_profile_plus, field_eq_profile_plus]
  have hIdentity : EntranceField.field source x h i + bx * (normalDirection nx h i + W * EntranceBoundaryPatch.heightUnit N i) -
      (EntranceField.field source y h i + by' * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i)) =
      (EntranceField.field source x h i - EntranceField.field source y h i) +
        (bx * (normalDirection nx h i + W * EntranceBoundaryPatch.heightUnit N i) -
          by' * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i)) := by ring
  change |EntranceField.field source x h i + bx * (normalDirection nx h i + W * EntranceBoundaryPatch.heightUnit N i) -
    (EntranceField.field source y h i + by' * (normalDirection ny h i + W * EntranceBoundaryPatch.heightUnit N i))| ≤ _
  rw [hIdentity]
  calc
    _ ≤ profileConstant N h * δ + (δ / h + (4 * δ) * (rawBound N / h + W)) :=
      (abs_add_le _ _).trans (add_le_add hProfile hCorrection)
    _ = _ := by
      dsimp [fieldConstant, W]
      simp only [div_eq_mul_inv, one_mul]
      ring

end BoundaryPatchLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
