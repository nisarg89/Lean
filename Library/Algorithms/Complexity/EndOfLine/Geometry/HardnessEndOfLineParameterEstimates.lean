import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineNeighborFieldGluing
import Mathlib.Tactic

/-!
# Dimension-free longitudinal estimates for the actual binary phases

Each tangent coordinate is 0 or ±1/2, so its absolute coordinate sum is
exactly twice its squared length. The resulting normalized dot parameter
is 2-Lipschitz in the coordinate sup norm, with no factor exponential in
the number of nodes or even linear in dimension. Endpoint boxes therefore
localize both incident phase parameters. The two normal-tube estimate is
also written explicitly for adjacent orthogonal phase lines.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace ParameterEstimates

open ThreeShellField
open scoped BigOperators

/-- The exact 0/half-valued tangent identity behind the parameter bound. -/
theorem tangent_abs_eq_twice_square {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (index : Fin (3 * N + 1)) :
    |SegmentField.tangent u v phase index| = 2 * (SegmentField.tangent u v phase index) ^ 2 := by
  rw [SegmentField.tangent_eq_flatten]
  refine Fin.cases ?_ (fun j => ?_) index
  · norm_num [SegmentField.flatten, SourceCollar.raisedTangent]
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change |RationalDirections.tangent u v phase coordinate.1 coordinate.2| =
      2 * RationalDirections.tangent u v phase coordinate.1 coordinate.2 ^ 2
    unfold RationalDirections.tangent
    split_ifs
    · cases hu : u coordinate.2 <;> cases hv : v coordinate.2 <;> norm_num [RationalTube.bit, hu, hv]
    · norm_num

theorem tangent_abs_sum {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    (∑ i, |SegmentField.tangent u v phase i|) = 2 * squareNorm (SegmentField.tangent u v phase) := by
  simp_rw [tangent_abs_eq_twice_square]
  rw [← Finset.mul_sum]
  rfl

/-- Literal dot-product sup-error estimate for the actual tangent. -/
theorem dot_error_bound {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (error : Fin (3 * N + 1) → ℚ) (r : ℚ) (hError : ∀ i, |error i| ≤ r) :
    |dot (SegmentField.tangent u v phase) error| ≤
      2 * r * squareNorm (SegmentField.tangent u v phase) := by
  calc
    _ ≤ ∑ i, |SegmentField.tangent u v phase i * error i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |SegmentField.tangent u v phase i| * |error i| := by simp only [abs_mul]
    _ ≤ ∑ i, |SegmentField.tangent u v phase i| * r := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hError i) (abs_nonneg _)
    _ = (∑ i, |SegmentField.tangent u v phase i|) * r := (Finset.sum_mul _ _ _).symm
    _ = 2 * r * squareNorm (SegmentField.tangent u v phase) := by rw [tangent_abs_sum]; ring

/-- Any coordinate box about a reference vertex bounds the relative
longitudinal parameter by 2r, with the actual nonloop proof discharging
its division denominator. -/
theorem relativeParameter_abs_le {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (vertex x : Fin (3 * N + 1) → ℚ) (r : ℚ)
    (hBox : ∀ i, |x i - vertex i| ≤ r) :
    |RationalCornerCut.relativeParameter vertex (SegmentField.tangent u v phase) x| ≤ 2 * r := by
  have hA : 0 < squareNorm (SegmentField.tangent u v phase) := by
    have h := SegmentField.tangent_squareNorm_lower u v hne phase
    linarith
  have hDot := dot_error_bound u v phase (OrthogonalProjection.difference vertex x) r hBox
  rw [RationalCornerCut.relativeParameter, abs_div, abs_of_pos hA]
  exact (div_le_iff₀ hA).mpr hDot

/-- Start boxes bound the actual supporting-line parameter. -/
theorem parameter_start_box {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (r : ℚ)
    (hBox : ∀ i, |x i - SegmentField.start u v phase i| ≤ r) :
    |RoutedPhaseField.parameter u v phase x| ≤ 2 * r :=
  relativeParameter_abs_le u v hne phase (SegmentField.start u v phase) x r hBox

/-- Finish boxes bound the rebased parameter t−1. -/
theorem parameter_finish_box {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (r : ℚ)
    (hBox : ∀ i, |x i - SegmentField.finish u v phase i| ≤ r) :
    |RoutedPhaseField.parameter u v phase x - 1| ≤ 2 * r := by
  have h := relativeParameter_abs_le u v hne phase (SegmentField.finish u v phase) x r hBox
  unfold SegmentField.tangent at h
  rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hne phase)] at h
  exact h

/-- The source pointer circuit is fixed while varying the rational
query, so every actual nonloop phase parameter is 2-Lipschitz. -/
theorem parameter_lipschitz {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase)
    (x y : Fin (3 * N + 1) → ℚ) (r : ℚ) (hClose : ∀ i, |x i - y i| ≤ r) :
    |RoutedPhaseField.parameter u v phase x - RoutedPhaseField.parameter u v phase y| ≤ 2 * r := by
  have hA : squareNorm (SegmentField.tangent u v phase) ≠ 0 := by
    have h := SegmentField.tangent_squareNorm_lower u v hne phase
    linarith
  have hDifference : RoutedPhaseField.parameter u v phase x - RoutedPhaseField.parameter u v phase y =
      RationalCornerCut.relativeParameter y (SegmentField.tangent u v phase) x := by
    unfold RoutedPhaseField.parameter OrthogonalProjection.lineParameter RationalCornerCut.relativeParameter
    rw [← sub_div]
    congr 1
    simp only [dot, SegmentField.tangent, OrthogonalProjection.difference, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hDifference]
  exact relativeParameter_abs_le u v hne phase y x r hClose

/-- If two incident orthogonal supporting lines are both within their
3h shell normals, the incoming parameter is within 6h of the shared bend. -/
theorem incoming_parameter_of_two_normals {N : ℕ} (u v u' v' : Fin N → Bool)
    (hne : u ≠ v) (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (hVertex : SegmentField.finish u v phase = SegmentField.start u' v' phase')
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hNonnegative : 0 ≤ h)
    (hOutgoingNormal : squareNorm (OrthogonalProjection.normal
      (SegmentField.start u' v' phase') (SegmentField.finish u' v' phase') x) ≤ 9 * h ^ 2) :
    |RoutedPhaseField.parameter u v phase x - 1| ≤ 6 * h := by
  have hBound := RationalCornerGuard.relative_error_bound (SegmentField.tangent u v phase)
    (OrthogonalProjection.normal (SegmentField.start u' v' phase') (SegmentField.finish u' v' phase') x)
    h hNonnegative (SegmentField.tangent_squareNorm_lower u v hne phase) hOutgoingNormal
  have hDot := CornerInterfaceGuards.transverse_dot_normal (SegmentField.start u' v' phase')
    (SegmentField.finish u' v' phase') x (SegmentField.tangent u v phase)
    (PhaseCornerField.tangents_orthogonal u v u' v' phase phase' hBlocks)
  rw [hDot, neg_div, abs_neg, ← hVertex] at hBound
  change |RationalCornerCut.relativeParameter (SegmentField.finish u v phase)
    (SegmentField.tangent u v phase) x| ≤ 6 * h at hBound
  unfold SegmentField.tangent at hBound
  rw [CornerInterfaces.relativeParameter_at_finish _ _ x (SegmentField.start_ne_finish u v hne phase)] at hBound
  exact hBound

end ParameterEstimates
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
