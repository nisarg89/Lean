import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineOrthogonalProjection
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourceCollar
import Mathlib.Tactic

/-!
# The actual rational three-shell field for a routed interior phase

Flatten the added height coordinate and the three binary blocks into one
finite vector. The actual phase endpoints supply its tangent; exact rational
orthogonal projection supplies its normal; the default is the disjoint
negative-height direction. Every nonloop phase has a quarter squared
length. Consequently the already explicit shell formula has a uniform
1/16 squared displacement for every query to its supporting line.
This is the interior-phase component of the source construction.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SegmentField

open ThreeShellField
open scoped BigOperators

/-- Height first, then the three blocks in canonical product order. -/
def flatten {N : ℕ} (x : SourceCollar.Ambient N) : Fin (3 * N + 1) → ℚ :=
  Fin.cases (x none) (fun index =>
    let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm index
    x (some coordinate))

/-- Canonical inverse coordinate address used by the finite writer. -/
def coordinateIndex {N : ℕ} : SourceCollar.Coordinate N → Fin (3 * N + 1)
  | none => 0
  | some coordinate => (finProdFinEquiv coordinate).succ

@[simp] theorem flatten_coordinate {N : ℕ} (x : SourceCollar.Ambient N)
    (coordinate : SourceCollar.Coordinate N) : flatten x (coordinateIndex coordinate) = x coordinate := by
  cases coordinate with
  | none => rfl
  | some pair =>
      change x (some (finProdFinEquiv.symm (finProdFinEquiv pair))) = x (some pair)
      rw [Equiv.symm_apply_apply]

/-- The default direction is constant and disjoint from all graph phases. -/
def defaultVector (N : ℕ) : Fin (3 * N + 1) → ℚ := Fin.cases (-1 / 2) (fun _ => 0)

def start {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Fin (3 * N + 1) → ℚ :=
  flatten (SourceCollar.raisedEdge u v phase 0)

def finish {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Fin (3 * N + 1) → ℚ :=
  flatten (SourceCollar.raisedEdge u v phase 1)

def tangent {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Fin (3 * N + 1) → ℚ :=
  OrthogonalProjection.difference (start u v phase) (finish u v phase)

/-- The difference of the actual phase endpoints is exactly the previously
used half-unit binary tangent, with zero height component. -/
theorem tangent_eq_flatten {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    tangent u v phase = flatten (SourceCollar.raisedTangent u v phase) := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · simp [tangent, OrthogonalProjection.difference, start, finish, flatten,
      SourceCollar.raisedEdge, SourceCollar.raisedTangent]
  · let coordinate : Fin 3 × Fin N := finProdFinEquiv.symm j
    change SourceCollar.raisedEdge u v phase 1 (some coordinate) -
      SourceCollar.raisedEdge u v phase 0 (some coordinate) =
        SourceCollar.raisedTangent u v phase (some coordinate)
    rcases coordinate with ⟨block, i⟩
    cases phase <;> fin_cases block
    all_goals
      first
      | change RationalTube.bit (u i) - RationalTube.bit (u i) = 0
        ring
      | change RationalTube.bit (v i) - RationalTube.bit (v i) = 0
        ring
      | change RationalTube.interpolateBit (u i) (v i) 1 -
          RationalTube.interpolateBit (u i) (v i) 0 =
            RationalTube.bit (v i) - RationalTube.bit (u i)
        dsimp [RationalTube.interpolateBit]
        ring

/-- Any actual changed bit gives one quarter squared tangent length. -/
theorem tangent_squareNorm_lower {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase) :
    1 / 4 ≤ squareNorm (tangent u v phase) := by
  obtain ⟨i, hi⟩ := RationalDirections.changing_coordinate u v hne
  let index := coordinateIndex (some (RationalTube.movingBlock phase, i))
  have hCoordinate : |tangent u v phase index| = 1 / 2 := by
    rw [tangent_eq_flatten]
    simpa [index, SourceCollar.raisedTangent, RationalDirections.tangent] using hi
  have hSquare : (tangent u v phase index) ^ 2 = 1 / 4 := by
    have h := congrArg (fun q : ℚ => q ^ 2) hCoordinate
    norm_num only [sq_abs] at h
    exact h
  exact hSquare ▸ coordinate_square_le (tangent u v phase) index

/-- The endpoints supplied to rational projection are provably distinct. -/
theorem start_ne_finish {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v) (phase : Phase) :
    start u v phase ≠ finish u v phase := by
  intro h
  have hZero : tangent u v phase = fun _ => 0 := by
    funext i
    simp [tangent, OrthogonalProjection.difference, h]
  have hLower := tangent_squareNorm_lower u v hne phase
  norm_num [hZero, squareNorm] at hLower

theorem default_squareNorm (N : ℕ) : squareNorm (defaultVector N) = 1 / 4 := by
  norm_num [squareNorm, defaultVector, Fin.sum_univ_succ]

/-- A graph tangent has zero height, so it is exactly perpendicular to
the default displacement. -/
theorem tangent_default_orthogonal {N : ℕ} (u v : Fin N → Bool) (phase : Phase) :
    dot (tangent u v phase) (defaultVector N) = 0 := by
  rw [tangent_eq_flatten]
  simp [dot, defaultVector, flatten, SourceCollar.raisedTangent, Fin.sum_univ_succ]

/-- One concrete finite rational vector formula around the actual phase
line, using its exact ordinary dot-product projection. -/
def field {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (h : ℚ) : Fin (3 * N + 1) → ℚ :=
  ThreeShellField.profile (tangent u v phase)
    (OrthogonalProjection.normal (start u v phase) (finish u v phase) x) (defaultVector N) h

/-- The interior-phase field never admits an extra zero, at any query to
its supporting line. All three-shell noncancellation premises are proved
from the concrete binary phase endpoints here. -/
theorem field_squareNorm_lower {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (h : ℚ) (hPositive : 0 < h) :
    1 / 16 ≤ squareNorm (field u v phase x h) := by
  apply ThreeShellField.profile_squareNorm_lower _ _ _ h hPositive
  · exact tangent_squareNorm_lower u v hne phase
  · rw [default_squareNorm]
  · exact OrthogonalProjection.normal_orthogonal _ _ x (start_ne_finish u v hne phase)
  · exact tangent_default_orthogonal u v phase

/-- A polynomially fine coordinate accuracy excludes every spurious
approximate zero in the concrete interior-phase region. -/
theorem field_not_approx_zero {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (h ε : ℚ)
    (hPositive : 0 < h) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16) :
    ¬ ∀ i, |field u v phase x h i| ≤ ε := by
  intro hSmall
  have hLower := field_squareNorm_lower u v hne phase x h hPositive
  have hUpper := squareNorm_le_coordinate_bound (field u v phase x h) ε hε hSmall
  linarith

end SegmentField
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
