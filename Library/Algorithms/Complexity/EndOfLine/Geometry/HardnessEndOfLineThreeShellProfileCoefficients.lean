import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineThreeShellField
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineTubeProxy
import Mathlib.Tactic

/-!
# Global rational clamp coefficients for the unchanged three-shell profile

The four branches at squared radius 1,4,9 are the same profile already used
by the geometric construction. Three ordinary clamp ramps express it with
one global coefficient formula. Their standard Mathlib min/max Lipschitz
estimates have already been packaged in `TubeProxy.clip_nonexpansive`.
This file adds only identities and explicit constants for this particular
profile; it does not alter the field at a shell boundary.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.ThreeShellBounds

open ThreeShellField

def innerRamp (q : ℚ) : ℚ := TubeProxy.clip q

def middleRamp (q : ℚ) : ℚ := TubeProxy.clip ((q - 1) / 3)

def outerRamp (q : ℚ) : ℚ := TubeProxy.clip ((q - 4) / 5)

def tangentCoefficient (q : ℚ) : ℚ := 1 - innerRamp q - middleRamp q + outerRamp q

def normalCoefficient (q : ℚ) : ℚ := innerRamp q - middleRamp q

def defaultCoefficient (q : ℚ) : ℚ := outerRamp q

private theorem clip_zero (t : ℚ) (ht : t ≤ 0) : TubeProxy.clip t = 0 := by
  simp [TubeProxy.clip, min_eq_left (show t ≤ 1 by linarith), max_eq_left ht]

private theorem clip_one (t : ℚ) (ht : 1 ≤ t) : TubeProxy.clip t = 1 := by
  simp [TubeProxy.clip, min_eq_right ht]

theorem ramps_inner (q : ℚ) (hq : 0 ≤ q) (hOne : q ≤ 1) :
    innerRamp q = q ∧ middleRamp q = 0 ∧ outerRamp q = 0 := by
  exact ⟨TubeProxy.clip_eq q hq hOne,
    clip_zero _ (by linarith), clip_zero _ (by linarith)⟩

theorem ramps_middle (q : ℚ) (hOne : 1 ≤ q) (hFour : q ≤ 4) :
    innerRamp q = 1 ∧ middleRamp q = (q - 1) / 3 ∧ outerRamp q = 0 := by
  exact ⟨clip_one q hOne, TubeProxy.clip_eq _ (by linarith) (by linarith),
    clip_zero _ (by linarith)⟩

theorem ramps_outer (q : ℚ) (hFour : 4 ≤ q) (hNine : q ≤ 9) :
    innerRamp q = 1 ∧ middleRamp q = 1 ∧ outerRamp q = (q - 4) / 5 := by
  exact ⟨clip_one _ (by linarith), clip_one _ (by linarith),
    TubeProxy.clip_eq _ (by linarith) (by linarith)⟩

theorem ramps_far (q : ℚ) (hNine : 9 ≤ q) :
    innerRamp q = 1 ∧ middleRamp q = 1 ∧ outerRamp q = 1 := by
  exact ⟨clip_one _ (by linarith), clip_one _ (by linarith), clip_one _ (by linarith)⟩

/-- Sum of coefficient magnitudes is exactly one in every shell, including
all three interfaces. The negative coefficient is the backwards tangent. -/
theorem coefficient_mass (q : ℚ) (hq : 0 ≤ q) :
    |tangentCoefficient q| + |normalCoefficient q| + |defaultCoefficient q| = 1 := by
  by_cases hOne : q ≤ 1
  · obtain ⟨hI, hM, hO⟩ := ramps_inner q hq hOne
    simp only [tangentCoefficient, normalCoefficient, defaultCoefficient, hI, hM, hO,
      sub_zero, add_zero, abs_zero]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - q), abs_of_nonneg hq]
    ring
  · by_cases hFour : q ≤ 4
    · obtain ⟨hI, hM, hO⟩ := ramps_middle q (by linarith) hFour
      simp only [tangentCoefficient, normalCoefficient, defaultCoefficient, hI, hM, hO,
        sub_self, zero_sub, add_zero, abs_neg, abs_zero]
      rw [abs_of_nonneg (by linarith : 0 ≤ (q - 1) / 3),
        abs_of_nonneg (by linarith : 0 ≤ 1 - (q - 1) / 3)]
      ring
    · by_cases hNine : q ≤ 9
      · obtain ⟨hI, hM, hO⟩ := ramps_outer q (by linarith) hNine
        simp only [tangentCoefficient, normalCoefficient, defaultCoefficient, hI, hM, hO,
          sub_self, zero_sub, abs_zero, add_zero]
        rw [abs_of_nonpos (by linarith : -1 + (q - 4) / 5 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ (q - 4) / 5)]
        ring
      · obtain ⟨hI, hM, hO⟩ := ramps_far q (by linarith)
        norm_num [tangentCoefficient, normalCoefficient, defaultCoefficient, hI, hM, hO]

theorem coefficient_bounds (q : ℚ) (hq : 0 ≤ q) :
    |tangentCoefficient q| ≤ 1 ∧ |normalCoefficient q| ≤ 1 ∧
      |defaultCoefficient q| ≤ 1 := by
  have hMass := coefficient_mass q hq
  have hT := abs_nonneg (tangentCoefficient q)
  have hN := abs_nonneg (normalCoefficient q)
  have hE := abs_nonneg (defaultCoefficient q)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem innerRamp_close (q r : ℚ) : |innerRamp q - innerRamp r| ≤ |q - r| :=
  TubeProxy.clip_nonexpansive q r

theorem middleRamp_close (q r : ℚ) :
    |middleRamp q - middleRamp r| ≤ |q - r| / 3 := by
  have h := TubeProxy.clip_nonexpansive ((q - 1) / 3) ((r - 1) / 3)
  have hIdentity : (q - 1) / 3 - (r - 1) / 3 = (q - r) / 3 := by ring
  simpa only [middleRamp, hIdentity, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3)] using h

theorem outerRamp_close (q r : ℚ) :
    |outerRamp q - outerRamp r| ≤ |q - r| / 5 := by
  have h := TubeProxy.clip_nonexpansive ((q - 4) / 5) ((r - 4) / 5)
  have hIdentity : (q - 4) / 5 - (r - 4) / 5 = (q - r) / 5 := by ring
  simpa only [outerRamp, hIdentity, abs_div,
    abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 5)] using h

/-- These global constants hold even when the two radii lie in different
shells. No branch-separation or equal-active-piece premise is needed. -/
theorem tangentCoefficient_close (q r : ℚ) :
    |tangentCoefficient q - tangentCoefficient r| ≤ 2 * |q - r| := by
  have hI := innerRamp_close q r
  have hM := middleRamp_close q r
  have hO := outerRamp_close q r
  have hTriangle : |tangentCoefficient q - tangentCoefficient r| ≤
      |innerRamp q - innerRamp r| + |middleRamp q - middleRamp r| +
        |outerRamp q - outerRamp r| := by
    calc
      _ = |-(innerRamp q - innerRamp r) - (middleRamp q - middleRamp r) +
          (outerRamp q - outerRamp r)| := by congr 1; unfold tangentCoefficient; ring
      _ ≤ |-(innerRamp q - innerRamp r) - (middleRamp q - middleRamp r)| +
          |outerRamp q - outerRamp r| := abs_add_le _ _
      _ ≤ _ := by
        have h := abs_sub (-(innerRamp q - innerRamp r)) (middleRamp q - middleRamp r)
        simpa only [abs_neg] using
          add_le_add h (le_refl |outerRamp q - outerRamp r|)
  have hAbs := abs_nonneg (q - r)
  linarith

theorem normalCoefficient_close (q r : ℚ) :
    |normalCoefficient q - normalCoefficient r| ≤ 2 * |q - r| := by
  have hI := innerRamp_close q r
  have hM := middleRamp_close q r
  have hTriangle : |normalCoefficient q - normalCoefficient r| ≤
      |innerRamp q - innerRamp r| + |middleRamp q - middleRamp r| := by
    calc
      _ = |(innerRamp q - innerRamp r) - (middleRamp q - middleRamp r)| := by
        congr 1
        unfold normalCoefficient
        ring
      _ ≤ _ := abs_sub _ _
  have hAbs := abs_nonneg (q - r)
  linarith

theorem defaultCoefficient_close (q r : ℚ) :
    |defaultCoefficient q - defaultCoefficient r| ≤ |q - r| := by
  have h := outerRamp_close q r
  have hAbs := abs_nonneg (q - r)
  unfold defaultCoefficient
  linarith

/-- Literal equality to the original profile, with its original weak branch
inequalities. This is an algebraic implementation identity, not a new field. -/
theorem profile_eq_coefficients {D : ℕ} (tangent normal default : Fin D → ℚ)
    (h : ℚ) (i : Fin D) :
    profile tangent normal default h i =
      tangentCoefficient (radiusParameter normal h) * tangent i +
      normalCoefficient (radiusParameter normal h) * normalDirection normal h i +
      defaultCoefficient (radiusParameter normal h) * default i := by
  let q := radiusParameter normal h
  have hq : 0 ≤ q := div_nonneg (squareNorm_nonnegative normal) (sq_nonneg h)
  by_cases hOne : q ≤ 1
  · obtain ⟨hI, hM, hO⟩ := ramps_inner q hq hOne
    simp only [profile, show radiusParameter normal h = q from rfl, if_pos hOne]
    simp only [tangentCoefficient, normalCoefficient, defaultCoefficient,
      show radiusParameter normal h = q from rfl, hI, hM, hO, blend]
    ring
  · by_cases hFour : q ≤ 4
    · obtain ⟨hI, hM, hO⟩ := ramps_middle q (by linarith) hFour
      simp only [profile, show radiusParameter normal h = q from rfl, if_neg hOne, if_pos hFour]
      simp only [tangentCoefficient, normalCoefficient, defaultCoefficient,
        show radiusParameter normal h = q from rfl, hI, hM, hO, blend, scaled]
      ring
    · by_cases hNine : q ≤ 9
      · obtain ⟨hI, hM, hO⟩ := ramps_outer q (by linarith) hNine
        simp only [profile, show radiusParameter normal h = q from rfl,
          if_neg hOne, if_neg hFour, if_pos hNine]
        simp only [tangentCoefficient, normalCoefficient, defaultCoefficient,
          show radiusParameter normal h = q from rfl, hI, hM, hO, blend, scaled]
        ring
      · obtain ⟨hI, hM, hO⟩ := ramps_far q (by linarith)
        simp [profile, show radiusParameter normal h = q from rfl,
          hOne, hFour, hNine, tangentCoefficient, normalCoefficient, defaultCoefficient,
          hI, hM, hO]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.ThreeShellBounds
