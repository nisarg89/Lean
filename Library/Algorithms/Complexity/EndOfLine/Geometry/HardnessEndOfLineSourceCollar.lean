import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineRoutedEndpoints
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalDirections
import Mathlib.Tactic

/-!
# A separated boundary entrance for the distinguished End-of-Line source

Add one height coordinate. The old routed graph lies at height 3/4; a
vertical segment joins the lower boundary to the known source node. Its
narrow tube meets the old graph only at the beginning of the source's own
outgoing first phase. Thus the distinguished source is a regular bend after
adding the entrance. A quantitative tangent-blend proof prevents a false
zero there. This writes the entrance geometry, not the global field.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace SourceCollar

/-- One height coordinate and the three routed binary blocks. -/
abbrev Coordinate (N : ℕ) := Option (Fin 3 × Fin N)
abbrev Ambient (N : ℕ) := Coordinate N → ℚ

/-- The original graph is placed on the horizontal interior slice. -/
def raisedEdge {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (t : ℚ) : Ambient N
  | none => 3 / 4
  | some (block, i) => RationalTube.point u v phase t block i

/-- A literal boundary-to-source vertical segment. Its lower endpoint is
on the cube boundary, while all its binary blocks remain interior. -/
def entrance {N : ℕ} (source : Fin N → Bool) (height : ℚ) : Ambient N
  | none => height
  | some (_, i) => RationalTube.bit (source i)

/-- The body projection is an actual coordinate projection. -/
def body {N : ℕ} (x : Ambient N) : Fin 3 → Fin N → ℚ :=
  fun block i => x (some (block, i))

/-- Closed coordinate tube in the enlarged cube. -/
def Close {N : ℕ} (x y : Ambient N) (r : ℚ) : Prop :=
  ∀ coordinate, |x coordinate - y coordinate| ≤ r

@[simp] theorem entrance_lower_height {N : ℕ} (source : Fin N → Bool) :
    entrance source 0 none = 0 := rfl

/-- The top entrance point is exactly the start of the first outgoing
phase; no hidden interpolation or connecting route is needed. -/
theorem entrance_top_eq_first_start {N : ℕ} (source target : Fin N → Bool) :
    entrance source (3 / 4) = raisedEdge source target .first 0 := by
  funext coordinate
  cases coordinate with
  | none => rfl
  | some pair =>
      rcases pair with ⟨block, i⟩
      fin_cases block <;>
        simp [entrance, raisedEdge, RationalTube.point, RationalTube.interpolateBit] <;> rfl

/-- The known source entrance has its three blocks in the usual node box. -/
theorem entrance_body_vertexTube {N : ℕ} (x : Ambient N)
    (source : Fin N → Bool) (height r : ℚ) (h : Close x (entrance source height) r) :
    RationalJunctions.VertexTube (body x) source r := by
  intro block i
  exact h (some (block, i))

/-- The two narrow tubes can overlap only close to the top entrance height. -/
theorem overlap_height {N : ℕ} (x : Ambient N) (source u v : Fin N → Bool)
    (height r t : ℚ) (phase : Phase)
    (hEntrance : Close x (entrance source height) r)
    (hGraph : Close x (raisedEdge u v phase t) r) :
    |height - 3 / 4| ≤ 2 * r := by
  have hE := hEntrance none
  have hG := hGraph none
  change |x none - height| ≤ r at hE
  change |x none - 3 / 4| ≤ r at hG
  calc
    _ = |(height - x none) + (x none - 3 / 4)| := by congr 1; ring
    _ ≤ |height - x none| + |x none - 3 / 4| := abs_add_le _ _
    _ = |x none - height| + |x none - 3 / 4| := by rw [abs_sub_comm height]
    _ ≤ 2 * r := by linarith

/-- Every old graph tube meeting the entrance is the source's own first
outgoing phase. In particular a different graph component cannot reach the
entrance, and no incoming edge creates a second junction at the source. -/
theorem overlap_only_source_first {N : ℕ}
    (P S : (Fin N → Bool) → (Fin N → Bool)) (source : Fin N → Bool)
    (hSource : P source = source) (x : Ambient N)
    (u v : Fin N → Bool) (hEdge : IsEdge P S u v)
    (phase : Phase) (height r t : ℚ) (hr : r < 1 / 4)
    (hEntrance : Close x (entrance source height) r)
    (hGraph : Close x (raisedEdge u v phase t) r) :
    phase = .first ∧ u = source ∧ v = S source ∧ |height - 3 / 4| ≤ 2 * r := by
  have hBox := entrance_body_vertexTube x source height r hEntrance
  have hIncomingImpossible (hV : v = source) : False := by
    have hU : u = source := by
      rw [← hEdge.2.1, hV, hSource]
    exact hEdge.2.2 (hU.trans hV.symm)
  cases phase with
  | first =>
      have hU : u = source := by
        apply RationalJunctions.equal_of_common_close (body x 0) u source r hr
        · intro i; simpa [body, raisedEdge, RationalTube.point] using hGraph (some (0, i))
        · exact hBox 0
      refine ⟨rfl, hU, ?_, overlap_height x source u v height r t .first hEntrance hGraph⟩
      rw [← hEdge.1, hU]
  | middle =>
      exfalso
      apply hIncomingImpossible
      apply RationalJunctions.equal_of_common_close (body x 2) v source r hr
      · intro i
        have h := hGraph (some (2, i))
        change |x (some (2, i)) - RationalTube.bit (v i)| ≤ r at h
        exact h
      · exact hBox 2
  | last =>
      exfalso
      apply hIncomingImpossible
      apply RationalJunctions.equal_of_common_close (body x 2) v source r hr
      · intro i
        have h := hGraph (some (2, i))
        change |x (some (2, i)) - RationalTube.bit (v i)| ≤ r at h
        exact h
      · exact hBox 2

/-- A successful entrance overlap on a nonloop edge is near the start of
that phase: its exact segment parameter is bounded by four tube radii. -/
theorem first_parameter_le_four_radius {N : ℕ} (x : Ambient N)
    (source target : Fin N → Bool) (hne : source ≠ target)
    (height r t : ℚ) (ht : 0 ≤ t)
    (hEntrance : Close x (entrance source height) r)
    (hGraph : Close x (raisedEdge source target .first t) r) : t ≤ 4 * r := by
  obtain ⟨i, hi⟩ := RationalDirections.changing_coordinate source target hne
  have hE := hEntrance (some (2, i))
  have hG := hGraph (some (2, i))
  change |x (some (2, i)) - RationalTube.bit (source i)| ≤ r at hE
  change |x (some (2, i)) - RationalTube.interpolateBit (source i) (target i) t| ≤ r at hG
  have hDistance : |RationalTube.interpolateBit (source i) (target i) t -
      RationalTube.bit (source i)| ≤ 2 * r := by
    calc
      _ = |(RationalTube.interpolateBit (source i) (target i) t - x (some (2, i))) +
          (x (some (2, i)) - RationalTube.bit (source i))| := by congr 1; ring
      _ ≤ |RationalTube.interpolateBit (source i) (target i) t - x (some (2, i))| +
          |x (some (2, i)) - RationalTube.bit (source i)| := abs_add_le _ _
      _ = |x (some (2, i)) - RationalTube.interpolateBit (source i) (target i) t| +
          |x (some (2, i)) - RationalTube.bit (source i)| := by
        rw [abs_sub_comm (RationalTube.interpolateBit (source i) (target i) t)]
      _ ≤ 2 * r := by linarith
  have hIdentity : RationalTube.interpolateBit (source i) (target i) t -
      RationalTube.bit (source i) =
      t * (RationalTube.bit (target i) - RationalTube.bit (source i)) := by
    dsimp [RationalTube.interpolateBit]
    ring
  rw [hIdentity, abs_mul, abs_of_nonneg ht, hi] at hDistance
  linarith

/-- Normalize the entrance tangent to the same half-unit scale as the
old graph tangent, in its new disjoint height coordinate. -/
def entranceTangent {N : ℕ} : Ambient N
  | none => 1 / 2
  | some _ => 0

def raisedTangent {N : ℕ} (u v : Fin N → Bool) (phase : Phase) : Ambient N
  | none => 0
  | some (block, i) => RationalDirections.tangent u v phase block i

def entranceBlend {N : ℕ} (source target : Fin N → Bool) (a b : ℚ) : Ambient N :=
  fun coordinate => a * entranceTangent coordinate +
    b * raisedTangent source target .first coordinate

/-- The formerly distinguished source is an ordinary nonzero bend after
adding the vertical entrance. The estimate is uniform in all source bits. -/
theorem entranceBlend_has_quarter_coordinate {N : ℕ} (source target : Fin N → Bool)
    (hne : source ≠ target) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hSum : a + b = 1) :
    ∃ coordinate, 1 / 4 ≤ |entranceBlend source target a b coordinate| := by
  by_cases hA : 1 / 2 ≤ a
  · refine ⟨none, ?_⟩
    change 1 / 4 ≤ |a * (1 / 2) + b * 0|
    rw [mul_zero, add_zero, abs_mul, abs_of_nonneg ha]
    norm_num
    linarith
  · have hB : 1 / 2 ≤ b := by linarith
    obtain ⟨i, hi⟩ := RationalDirections.changing_coordinate source target hne
    refine ⟨some (2, i), ?_⟩
    change 1 / 4 ≤ |a * 0 + b * RationalDirections.tangent source target .first 2 i|
    rw [mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
    simpa [RationalDirections.tangent, RationalTube.movingBlock, hi] using
      (show (1 : ℚ) / 4 ≤ b * (1 / 2) by linarith)

end SourceCollar
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
