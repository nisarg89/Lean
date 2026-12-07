import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalCornerGuard
import Mathlib.Tactic

/-!
# Concrete guarded corner fields for the binary routed graph

All route vectors used at same-edge bends and graph junctions move distinct
blocks. Their dot product is therefore zero. One global speed, the ambient
dimension 3N+1, dominates every pair of squared tangent lengths, so the
rational corner routine has a uniform nonzero shell profile with no missing
orthogonality or speed adapter. The matching straight-field normalization
is written explicitly as well.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PhaseCornerField

open ThreeShellField SegmentField
open scoped BigOperators

/-- One rational polynomially bounded speed for every phase and junction. -/
def speed (N : ℕ) : ℚ := (3 * N + 1 : ℕ)

theorem speed_positive (N : ℕ) : 0 < speed N := by
  unfold speed
  exact_mod_cast (show 0 < 3 * N + 1 by omega)

/-- The actual flattened binary tangent has each coordinate at most 1/2. -/
theorem tangent_coordinate_bound {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (i : Fin (3 * N + 1)) : |SegmentField.tangent u v phase i| ≤ 1 / 2 := by
  rw [SegmentField.tangent_eq_flatten]
  refine Fin.cases ?_ (fun j => ?_) i
  · norm_num [SegmentField.flatten, SourceCollar.raisedTangent]
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change |RationalDirections.tangent u v phase coordinate.1 coordinate.2| ≤ 1 / 2
    exact RationalDirections.tangent_abs_le_half _ _ _ _ _

theorem tangent_squareNorm_upper {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    squareNorm (SegmentField.tangent u v phase) ≤ speed N / 4 := by
  have h := ThreeShellField.squareNorm_le_coordinate_bound
    (SegmentField.tangent u v phase) (1 / 2) (by norm_num)
    (tangent_coordinate_bound u v phase)
  calc
    _ ≤ ((3 * N + 1 : ℕ) : ℚ) * (1 / 2) ^ 2 := h
    _ = speed N / 4 := by norm_num [speed] <;> ring

/-- Disjoint moving blocks give exact rational dot-product orthogonality,
including corners made from two different incident graph edges. -/
theorem tangents_orthogonal {N : ℕ} (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase') :
    dot (SegmentField.tangent u v phase) (SegmentField.tangent u' v' phase') = 0 := by
  rw [SegmentField.tangent_eq_flatten, SegmentField.tangent_eq_flatten]
  unfold dot
  apply Finset.sum_eq_zero
  intro index _
  refine Fin.cases ?_ (fun j => ?_) index
  · simp [SegmentField.flatten, SourceCollar.raisedTangent]
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change RationalDirections.tangent u v phase coordinate.1 coordinate.2 *
      RationalDirections.tangent u' v' phase' coordinate.1 coordinate.2 = 0
    by_cases hFirst : coordinate.1 = RationalTube.movingBlock phase
    · have hSecond : coordinate.1 ≠ RationalTube.movingBlock phase' := by
        intro h
        exact hBlocks (hFirst.symm.trans h)
      simp [RationalDirections.tangent, hSecond]
    · simp [RationalDirections.tangent, hFirst]

/-- The same global speed covers both exact squared tangent lengths. -/
theorem speed_covers_pair {N : ℕ} (u v u' v' : Fin N → Bool) (phase phase' : Phase) :
    squareNorm (SegmentField.tangent u v phase) +
      squareNorm (SegmentField.tangent u' v' phase') ≤ speed N := by
  have hOne := tangent_squareNorm_upper u v phase
  have hTwo := tangent_squareNorm_upper u' v' phase'
  have hPositive := speed_positive N
  linarith

/-- The normalized straight velocity used at the corner interfaces. -/
def straightVelocity {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Fin (3 * N + 1) → ℚ :=
  scaled (speed N / squareNorm (SegmentField.tangent u v phase)) (SegmentField.tangent u v phase)

/-- Global speed scaling preserves the quarter squared-length lower bound. -/
theorem straightVelocity_squareNorm_lower {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) : 1 / 4 ≤ squareNorm (straightVelocity u v phase) := by
  let A := squareNorm (SegmentField.tangent u v phase)
  have hA : 0 < A := by
    have h := SegmentField.tangent_squareNorm_lower u v hne phase
    dsimp [A]
    linarith
  have hSpeed : A ≤ speed N := by
    have h := tangent_squareNorm_upper u v phase
    have hp := speed_positive N
    dsimp [A]
    linarith
  have hScale : 1 ≤ speed N / A := (le_div_iff₀ hA).mpr (by simpa using hSpeed)
  rw [straightVelocity, squareNorm_scaled]
  have hSquare : 1 ≤ (speed N / A) ^ 2 := by nlinarith
  have hProduct : A ≤ (speed N / A) ^ 2 * A := by
    simpa using mul_le_mul_of_nonneg_right hSquare hA.le
  exact (SegmentField.tangent_squareNorm_lower u v hne phase).trans hProduct

/-- The actual straight field at the common global normalization. -/
def straightField {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) : Fin (3 * N + 1) → ℚ :=
  ThreeShellField.profile (straightVelocity u v phase)
    (OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x)
    (SegmentField.defaultVector N) h

theorem straightField_squareNorm_lower {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h) :
    1 / 16 ≤ squareNorm (straightField u v phase x h) := by
  apply ThreeShellField.profile_squareNorm_lower _ _ _ h hPositive
  · exact straightVelocity_squareNorm_lower u v hne phase
  · rw [SegmentField.default_squareNorm]
  · rw [straightVelocity, dot_scaled_left, SegmentField.tangent,
      OrthogonalProjection.normal_orthogonal _ _ x (SegmentField.start_ne_finish u v hne phase), mul_zero]
  · rw [straightVelocity, dot_scaled_left, SegmentField.tangent_default_orthogonal, mul_zero]

/-- The actual guarded corner routine for two disjoint-block phases. -/
def field {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (phase phase' : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  RationalCornerGuard.field vertex (SegmentField.tangent u v phase)
    (SegmentField.tangent u' v' phase') x (SegmentField.defaultVector N) H h (speed N)

/-- All analytic premises of the corner routine follow from the actual
binary endpoints, the disjoint moving blocks, and fixed scalar widths. -/
theorem field_squareNorm_lower {N : ℕ} (vertex : Fin (3 * N + 1) → ℚ)
    (u v u' v' : Fin N → Bool) (hne : u ≠ v) (hne' : u' ≠ v') (phase phase' : Phase)
    (hBlocks : RationalTube.movingBlock phase ≠ RationalTube.movingBlock phase')
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) :
    1 / 16 ≤ squareNorm (field vertex u v u' v' phase phase' x H h) := by
  apply RationalCornerGuard.field_squareNorm_lower _ _ _ _ _ H h (speed N) hPositive hGap
  · exact SegmentField.tangent_squareNorm_lower u v hne phase
  · exact SegmentField.tangent_squareNorm_lower u' v' hne' phase'
  · exact tangents_orthogonal u v u' v' phase phase' hBlocks
  · exact speed_covers_pair u v u' v' phase phase'
  · have h := speed_positive N
    have hNat : (1 : ℚ) ≤ speed N := by
      unfold speed
      exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)
    linarith
  · rw [SegmentField.default_squareNorm]
  · exact SegmentField.tangent_default_orthogonal u v phase
  · exact SegmentField.tangent_default_orthogonal u' v' phase'

/-- The shared-node bend uses precisely the graph's incoming last and
outgoing first phases, whose moving blocks are disjoint by construction. -/
theorem graph_junction_field_squareNorm_lower {N : ℕ} (u v w : Fin N → Bool)
    (hIn : u ≠ v) (hOut : v ≠ w) (x : Fin (3 * N + 1) → ℚ)
    (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H) :
    1 / 16 ≤ squareNorm (field (SegmentField.finish u v .last)
      u v v w .last .first x H h) :=
  field_squareNorm_lower _ u v v w hIn hOut .last .first (by decide) x H h hPositive hGap

end PhaseCornerField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
