import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineCornerLipschitz
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalBoundary
import Mathlib.Tactic

/-!
# Actual straight and endpoint-cap Lipschitz bounds on the cube

The concrete phase parameter is 2-Lipschitz, so its ordinary projection
normal is 2-Lipschitz. On the cube this normal has coordinate magnitude at
most three, while the globally normalized velocity is bounded by twice
the ambient speed. The shared cross-shell theorem therefore gives a
literal polynomial straight-field constant. Clipped endpoint tapering
adds the explicit coefficient budget δ/H; both endpoint caps inherit a
polynomial Lipschitz bound without matching-shell assumptions.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace StraightCapLipschitz

open ThreeShellField

/-- Actual phase starts lie in the unit cube. -/
theorem start_in_cube {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    StrongSpernerDisplacement.InUnitCube (SegmentField.start u v phase) := by
  intro index
  refine Fin.cases ?_ (fun j => ?_) index
  · norm_num [SegmentField.start, SegmentField.flatten, SourceCollar.raisedEdge]
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    have h := GlobalBoundary.point_in_quarter_cube u v phase 0 (by norm_num) (by norm_num) coordinate.1 coordinate.2
    change 0 ≤ RationalTube.point u v phase 0 coordinate.1 coordinate.2 ∧
      RationalTube.point u v phase 0 coordinate.1 coordinate.2 ≤ 1
    constructor <;> linarith

/-- The actual line normal has coordinate error at most 2δ. -/
theorem normal_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (δ : ℚ) (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ)
    (i : Fin (3 * N + 1)) :
    |OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x i -
      OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) y i| ≤ 2 * δ := by
  have hParameter := ParameterEstimates.parameter_lipschitz u v hne phase x y δ hClose
  have hIdentity : OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x i -
      OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) y i =
      (RoutedPhaseField.parameter u v phase x - RoutedPhaseField.parameter u v phase y) *
        SegmentField.tangent u v phase i - (x i - y i) := by
    dsimp [OrthogonalProjection.normal, OrthogonalProjection.projection, OrthogonalProjection.point,
      OrthogonalProjection.difference, RoutedPhaseField.parameter, SegmentField.tangent]
    ring
  have hProduct := mul_le_mul hParameter (PhaseCornerField.tangent_coordinate_bound u v phase i)
    (abs_nonneg _) (by positivity : 0 ≤ 2 * δ)
  rw [hIdentity]
  have h := (abs_sub
    ((RoutedPhaseField.parameter u v phase x - RoutedPhaseField.parameter u v phase y) * SegmentField.tangent u v phase i)
    (x i - y i)).trans (add_le_add (by simpa only [abs_mul] using hProduct) (hClose i))
  nlinarith

/-- A simple absolute normal bound on the whole cube, not just its active
shell. This permits the profile theorem to cross arbitrary shell branches. -/
theorem normal_coordinate_bound_on_cube {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (i : Fin (3 * N + 1)) :
    |OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x i| ≤ 3 := by
  have hStart := start_in_cube u v phase
  have hBox : ∀ j, |x j - SegmentField.start u v phase j| ≤ 1 := by
    intro j
    rw [abs_le]
    constructor <;> linarith [(hx j).1, (hx j).2, (hStart j).1, (hStart j).2]
  have hParameter := ParameterEstimates.parameter_start_box u v hne phase x 1 hBox
  have hStartAbs : |SegmentField.start u v phase i| ≤ 1 := by
    rw [abs_of_nonneg (hStart i).1]
    exact (hStart i).2
  have hXAbs : |x i| ≤ 1 := by rw [abs_of_nonneg (hx i).1]; exact (hx i).2
  have hProduct := mul_le_mul hParameter (PhaseCornerField.tangent_coordinate_bound u v phase i)
    (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 2 * 1)
  have hIdentity : OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x i =
      SegmentField.start u v phase i + RoutedPhaseField.parameter u v phase x * SegmentField.tangent u v phase i - x i := by
    rfl
  rw [hIdentity]
  calc
    _ ≤ |SegmentField.start u v phase i + RoutedPhaseField.parameter u v phase x * SegmentField.tangent u v phase i| + |x i| := abs_sub _ _
    _ ≤ |SegmentField.start u v phase i| + |RoutedPhaseField.parameter u v phase x * SegmentField.tangent u v phase i| + |x i| :=
      add_le_add
        (abs_add_le (SegmentField.start u v phase i)
          (RoutedPhaseField.parameter u v phase x * SegmentField.tangent u v phase i))
        (le_refl |x i|)
    _ ≤ 3 := by rw [abs_mul]; nlinarith

def rawBound (N : ℕ) : ℚ := 4 * PhaseCornerField.speed N + 4

def coordinateBound (N : ℕ) (h : ℚ) : ℚ := max (rawBound N) (rawBound N / h)

def straightConstant (N : ℕ) (h : ℚ) : ℚ :=
  2 * ThreeShellBounds.polynomialLipschitzConstant (3 * N + 1) (rawBound N) h

theorem rawBound_positive (N : ℕ) : 0 < rawBound N := by
  dsimp [rawBound]
  have h := PhaseCornerField.speed_positive N
  linarith

/-- The unchanged actual globally normalized straight velocity has a
polynomial coordinate bound, independently of its active shell. -/
theorem velocity_coordinate_bound {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (i : Fin (3 * N + 1)) :
    |PhaseCornerField.straightVelocity u v phase i| ≤ 2 * PhaseCornerField.speed N := by
  have hIdentity : PhaseCornerField.straightVelocity u v phase i = PhaseCornerField.speed N *
      (SegmentField.tangent u v phase i / squareNorm (SegmentField.tangent u v phase)) := by
    dsimp [PhaseCornerField.straightVelocity, scaled]
    ring
  rw [hIdentity, abs_mul, abs_of_pos (PhaseCornerField.speed_positive N)]
  have h := mul_le_mul_of_nonneg_left (CornerLipschitz.normalized_tangent_coordinate_bound u v hne phase i)
    (PhaseCornerField.speed_positive N).le
  rw [mul_comm 2]
  exact h

theorem default_coordinate_bound (N : ℕ) (i : Fin (3 * N + 1)) :
    |SegmentField.defaultVector N i| ≤ rawBound N := by
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [SegmentField.defaultVector, rawBound]
    have hs := PhaseCornerField.speed_positive N
    linarith
  · simp only [SegmentField.defaultVector, Fin.cases_succ, abs_zero]
    exact (rawBound_positive N).le

/-- A bounded input triple for every actual straight-field evaluation on
the unit cube, including queries in its inactive outer region. -/
theorem straight_input_bounds {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) :
    (∀ i, |PhaseCornerField.straightVelocity u v phase i| ≤ rawBound N) ∧
    (∀ i, |OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x i| ≤ rawBound N) ∧
    (∀ i, |SegmentField.defaultVector N i| ≤ rawBound N) := by
  have hs := PhaseCornerField.speed_positive N
  refine ⟨?_, ?_, default_coordinate_bound N⟩
  · intro i
    have h := velocity_coordinate_bound u v hne phase i
    dsimp [rawBound]
    linarith
  · intro i
    have h := normal_coordinate_bound_on_cube u v hne phase x hx i
    dsimp [rawBound]
    linarith

theorem straight_coordinate_bound {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x) (h : ℚ) (hPositive : 0 < h)
    (i : Fin (3 * N + 1)) : |PhaseCornerField.straightField u v phase x h i| ≤ coordinateBound N h := by
  obtain ⟨hV, hN, hE⟩ := straight_input_bounds u v hne phase x hx
  exact ThreeShellBounds.profile_coordinate_bound _ _ _ (rawBound N) h (rawBound_positive N).le hPositive hV hN hE i

/-- The actual straight field has an explicit polynomial Lipschitz bound
on the whole unit cube, including every pair of different shell branches. -/
theorem straight_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (h δ : ℚ) (hPositive : 0 < h) (hδ : 0 ≤ δ)
    (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |PhaseCornerField.straightField u v phase x h i - PhaseCornerField.straightField u v phase y h i| ≤ straightConstant N h * δ := by
  obtain ⟨hV, hNx, hE⟩ := straight_input_bounds u v hne phase x hx
  obtain ⟨_, hNy, _⟩ := straight_input_bounds u v hne phase y hy
  have h := ThreeShellBounds.profile_close_polynomial
    (PhaseCornerField.straightVelocity u v phase)
    (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x)
    (SegmentField.defaultVector N) (PhaseCornerField.straightVelocity u v phase)
    (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) y)
    (SegmentField.defaultVector N) (rawBound N) h (2 * δ) (rawBound_positive N).le hPositive (by positivity)
    hV hNx hE hV hNy hE (by intro j; simpa using show 0 ≤ 2 * δ by positivity)
    (normal_close u v hne phase x y δ hδ hClose) (by intro j; simpa using show 0 ≤ 2 * δ by positivity) i
  dsimp [straightConstant, PhaseCornerField.straightField]
  convert h using 1 <;> ring

/-- The fixed clipped affine endpoint coefficient has error budget δ/H
when its longitudinal input has error budget 2δ. -/
theorem coefficient_close (H d e δ : ℚ) (hH : 0 < H) (hδ : 0 ≤ δ) (hde : |d - e| ≤ 2 * δ) :
    |EndpointCaps.coefficient H d - EndpointCaps.coefficient H e| ≤ δ / H := by
  have hClip := TubeProxy.clip_nonexpansive ((d + H) / (2 * H)) ((e + H) / (2 * H))
  have hIdentity : (d + H) / (2 * H) - (e + H) / (2 * H) = (d - e) / (2 * H) := by ring
  rw [hIdentity, abs_div, abs_of_pos (by linarith : 0 < 2 * H)] at hClip
  have hDiv := div_le_div_of_nonneg_right hde (by linarith : 0 ≤ 2 * H)
  have hCancel : (2 * δ) / (2 * H) = δ / H := by ring
  exact hClip.trans (by simpa only [hCancel] using hDiv)

/-- A literal taper product estimate, used for both endpoint directions. -/
theorem taper_close {D : ℕ} (f g default : Fin D → ℚ) (H d e δ L C B : ℚ)
    (hH : 0 < H) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hde : |d - e| ≤ 2 * δ) (hf : ∀ i, |f i - g i| ≤ L * δ)
    (hg : ∀ i, |g i| ≤ C) (hDefault : ∀ i, |default i| ≤ B) (i : Fin D) :
    |EndpointCaps.taper f default H d i - EndpointCaps.taper g default H e i| ≤
      (L + (C + B) / H) * δ := by
  let a := EndpointCaps.coefficient H d
  let b := EndpointCaps.coefficient H e
  have hA := EndpointCaps.coefficient_bounds H d
  have hCoefficient := coefficient_close H d e δ hH hδ hde
  have hDifference : |g i - default i| ≤ C + B := (abs_sub _ _).trans (add_le_add (hg i) (hDefault i))
  have hIdentity : EndpointCaps.taper f default H d i - EndpointCaps.taper g default H e i =
      a * (f i - g i) + (a - b) * (g i - default i) := by
    dsimp [EndpointCaps.taper, blend, a, b]
    ring
  rw [hIdentity]
  have hAbsA : |a| ≤ 1 := by rw [abs_of_nonneg hA.1]; exact hA.2
  have hLδ : 0 ≤ L * δ := (abs_nonneg (f i - g i)).trans (hf i)
  have hLeft := mul_le_mul hAbsA (hf i) (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 1)
  have hRight := mul_le_mul hCoefficient hDifference (abs_nonneg _) (div_nonneg hδ hH.le)
  have hTriangle := abs_add_le (a * (f i - g i)) ((a - b) * (g i - default i))
  rw [abs_mul, abs_mul] at hTriangle
  have hTarget : 1 * (L * δ) + (δ / H) * (C + B) = (L + (C + B) / H) * δ := by ring
  exact hTriangle.trans ((add_le_add hLeft hRight).trans_eq hTarget)

/-- One common explicit cap constant for both genuine endpoint types. -/
def capConstant (N : ℕ) (H h : ℚ) : ℚ :=
  straightConstant N h + (coordinateBound N h + rawBound N) / H

theorem start_cap_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |EndpointCaps.startField u v phase x H h i - EndpointCaps.startField u v phase y H h i| ≤ capConstant N H h * δ := by
  exact taper_close _ _ _ H _ _ δ (straightConstant N h) (coordinateBound N h) (rawBound N)
    hH hδ ((rawBound_positive N).le.trans (le_max_left _ _)) (rawBound_positive N).le
    (ParameterEstimates.parameter_lipschitz u v hne phase x y δ hClose)
    (straight_close u v hne phase x y hx hy h δ hPositive hδ hClose)
    (straight_coordinate_bound u v hne phase y hy h hPositive) (default_coordinate_bound N) i

theorem finish_cap_close {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |EndpointCaps.finishField u v phase x H h i - EndpointCaps.finishField u v phase y H h i| ≤ capConstant N H h * δ := by
  have hParameter : |(1 - RoutedPhaseField.parameter u v phase x) - (1 - RoutedPhaseField.parameter u v phase y)| ≤ 2 * δ := by
    have h := ParameterEstimates.parameter_lipschitz u v hne phase x y δ hClose
    have hEq : 1 - RoutedPhaseField.parameter u v phase x - (1 - RoutedPhaseField.parameter u v phase y) =
        -(RoutedPhaseField.parameter u v phase x - RoutedPhaseField.parameter u v phase y) := by ring
    simpa only [hEq, abs_neg] using h
  exact taper_close _ _ _ H _ _ δ (straightConstant N h) (coordinateBound N h) (rawBound N)
    hH hδ ((rawBound_positive N).le.trans (le_max_left _ _)) (rawBound_positive N).le hParameter
    (straight_close u v hne phase x y hx hy h δ hPositive hδ hClose)
    (straight_coordinate_bound u v hne phase y hy h hPositive) (default_coordinate_bound N) i

end StraightCapLipschitz
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
