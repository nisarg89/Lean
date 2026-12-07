import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLinePhaseAdjacency
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineTubeProxy
import Mathlib.Tactic

/-!
# Literal endpoint tapers and extraction of genuine End-of-Line answers

A missing phase neighbor is capped by blending its actual three-shell
field with the default, using a clipped affine longitudinal parameter.
The cap equals the straight routine on its inward cut plane and equals
 the default on its outward cut plane. Every approximate zero is proved
to lie in a small box of the actual endpoint; literal coordinate rounding
then gives the existing End-of-Line answer predicate. The distinguished
source cap is deliberately not used: its entrance is a separate boundary
patch.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace EndpointCaps

open ThreeShellField

/-- At the final shell boundary the interpolation is already the exact
constant default, so a closed support test is harmless. -/
theorem profile_eq_default_of_nine_le {D : ℕ}
    (tangent normal default : Fin D → ℚ) (h : ℚ)
    (hQ : 9 ≤ radiusParameter normal h) : profile tangent normal default h = default := by
  have hOne : ¬ radiusParameter normal h ≤ 1 := by linarith
  have hFour : ¬ radiusParameter normal h ≤ 4 := by linarith
  unfold profile
  rw [if_neg hOne, if_neg hFour]
  split_ifs with hNine
  · have hEq : radiusParameter normal h = 9 := le_antisymm hNine hQ
    funext i
    norm_num [hEq, blend, scaled]
  · rfl

theorem profile_eq_default_of_far {D : ℕ}
    (tangent normal default : Fin D → ℚ) (h : ℚ) (hPositive : 0 < h)
    (hNormal : 9 * h ^ 2 ≤ squareNorm normal) : profile tangent normal default h = default := by
  apply profile_eq_default_of_nine_le
  exact (le_div_iff₀ (sq_pos_of_pos hPositive)).mpr hNormal

/-- Fixed affine cap coefficient; all operations are rational. -/
def coefficient (H d : ℚ) : ℚ := TubeProxy.clip ((d + H) / (2 * H))

theorem coefficient_bounds (H d : ℚ) : 0 ≤ coefficient H d ∧ coefficient H d ≤ 1 :=
  TubeProxy.clip_bounds _

theorem coefficient_zero (H d : ℚ) (hH : 0 < H) (hd : d ≤ -H) : coefficient H d = 0 := by
  have hRatio : (d + H) / (2 * H) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold coefficient TubeProxy.clip
  exact max_eq_left ((min_le_left _ _).trans hRatio)

theorem coefficient_one (H d : ℚ) (hH : 0 < H) (hd : H ≤ d) : coefficient H d = 1 := by
  have hRatio : 1 ≤ (d + H) / (2 * H) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  simp [coefficient, TubeProxy.clip, min_eq_right hRatio]

/-- The actual cap is a blend of two completely specified local routines. -/
def taper {D : ℕ} (straight default : Fin D → ℚ) (H d : ℚ) : Fin D → ℚ :=
  blend (coefficient H d) straight (1 - coefficient H d) default

theorem taper_outward {D : ℕ} (straight default : Fin D → ℚ) (H d : ℚ)
    (hH : 0 < H) (hd : d ≤ -H) : taper straight default H d = default := by
  funext i
  simp [taper, blend, coefficient_zero H d hH hd]

theorem taper_inward {D : ℕ} (straight default : Fin D → ℚ) (H d : ℚ)
    (hH : 0 < H) (hd : H ≤ d) : taper straight default H d = straight := by
  funext i
  simp [taper, blend, coefficient_one H d hH hd]

theorem taper_same {D : ℕ} (default : Fin D → ℚ) (H d : ℚ) :
    taper default default H d = default := by
  funext i
  dsimp [taper, blend]
  ring

/-- A start endpoint uses signed distance t into the first phase. -/
def startField {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  taper (PhaseCornerField.straightField u v phase x h) (SegmentField.defaultVector N) H
    (OrthogonalProjection.lineParameter (SegmentField.start u v phase) (SegmentField.finish u v phase) x)

/-- A finish endpoint reverses the longitudinal parameter to 1−t. -/
def finishField {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  taper (PhaseCornerField.straightField u v phase x h) (SegmentField.defaultVector N) H
    (1 - OrthogonalProjection.lineParameter (SegmentField.start u v phase) (SegmentField.finish u v phase) x)

/-- Coordinate accuracy below the shell gap excludes every vector with
quarter-sixteenth squared displacement. -/
theorem not_small_of_lower {D : ℕ} (f : Fin D → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (hAccuracy : (D : ℚ) * ε ^ 2 < 1 / 16) (hLower : 1 / 16 ≤ squareNorm f) :
    ¬ ∀ i, |f i| ≤ ε := by
  intro hSmall
  have hUpper := squareNorm_le_coordinate_bound f ε hε hSmall
  linarith

/-- Every approximate zero of the literal taper lies strictly between
its two cut planes and strictly inside the final radial shell. -/
theorem taper_approx_localizes {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (x : Fin (3 * N + 1) → ℚ) (H h d ε : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hε : 0 ≤ ε)
    (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |taper (PhaseCornerField.straightField u v phase x h)
      (SegmentField.defaultVector N) H d i| ≤ ε) :
    -H < d ∧ d < H ∧
      squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
        (SegmentField.finish u v phase) x) < 9 * h ^ 2 := by
  have hDefault : 1 / 16 ≤ squareNorm (SegmentField.defaultVector N) := by
    rw [SegmentField.default_squareNorm]
    norm_num
  have hLow : -H < d := by
    by_contra hNot
    have hEq := taper_outward (PhaseCornerField.straightField u v phase x h)
      (SegmentField.defaultVector N) H d hH (le_of_not_gt hNot)
    rw [hEq] at hSmall
    exact not_small_of_lower _ ε hε hAccuracy hDefault hSmall
  have hHigh : d < H := by
    by_contra hNot
    have hEq := taper_inward (PhaseCornerField.straightField u v phase x h)
      (SegmentField.defaultVector N) H d hH (le_of_not_gt hNot)
    rw [hEq] at hSmall
    exact not_small_of_lower _ ε hε hAccuracy
      (PhaseCornerField.straightField_squareNorm_lower u v hne phase x h hPositive) hSmall
  refine ⟨hLow, hHigh, ?_⟩
  by_contra hNot
  have hStraight : PhaseCornerField.straightField u v phase x h = SegmentField.defaultVector N :=
    profile_eq_default_of_far _ _ _ h hPositive (le_of_not_gt hNot)
  rw [hStraight, taper_same] at hSmall
  exact not_small_of_lower _ ε hε hAccuracy hDefault hSmall

/-- A shell-normal bound controls every literal coordinate without
introducing a square-root into the field or its implementation. -/
theorem normal_coordinate_bound {D : ℕ} (normal : Fin D → ℚ) (h : ℚ)
    (hNonnegative : 0 ≤ h) (hNormal : squareNorm normal ≤ 9 * h ^ 2) (i : Fin D) :
    |normal i| ≤ 3 * h := by
  have hi := coordinate_square_le normal i
  have hAbs := abs_nonneg (normal i)
  have hSquare := sq_abs (normal i)
  nlinarith

/-- The longitudinal and radial cap bounds imply a small coordinate box
of the actual start endpoint, with dimension-free radius H/2+3h. -/
theorem start_box {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hNonnegative : 0 ≤ h)
    (hParameter : |OrthogonalProjection.lineParameter (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x| ≤ H)
    (hNormal : squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) ≤ 9 * h ^ 2) :
    ∀ i, |x i - SegmentField.start u v phase i| ≤ H / 2 + 3 * h := by
  intro i
  let t := OrthogonalProjection.lineParameter (SegmentField.start u v phase) (SegmentField.finish u v phase) x
  let normal := OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x
  have hIdentity : x i - SegmentField.start u v phase i = t * SegmentField.tangent u v phase i - normal i := by
    dsimp [t, normal, SegmentField.tangent, OrthogonalProjection.normal,
      OrthogonalProjection.projection, OrthogonalProjection.point, OrthogonalProjection.difference]
    ring
  have hProduct : |t| * |SegmentField.tangent u v phase i| ≤ H * (1 / 2) :=
    mul_le_mul hParameter (PhaseCornerField.tangent_coordinate_bound u v phase i) (abs_nonneg _) hH
  rw [hIdentity]
  calc
    _ ≤ |t * SegmentField.tangent u v phase i| + |normal i| := abs_sub _ _
    _ = |t| * |SegmentField.tangent u v phase i| + |normal i| := by rw [abs_mul]
    _ ≤ H * (1 / 2) + 3 * h := add_le_add hProduct (normal_coordinate_bound normal h hNonnegative hNormal i)
    _ = _ := by ring

/-- The corresponding finish box is obtained by rebasing t to t−1. -/
theorem finish_box {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hH : 0 ≤ H) (hNonnegative : 0 ≤ h)
    (hParameter : |OrthogonalProjection.lineParameter (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x - 1| ≤ H)
    (hNormal : squareNorm (OrthogonalProjection.normal (SegmentField.start u v phase)
      (SegmentField.finish u v phase) x) ≤ 9 * h ^ 2) :
    ∀ i, |x i - SegmentField.finish u v phase i| ≤ H / 2 + 3 * h := by
  intro i
  let t := OrthogonalProjection.lineParameter (SegmentField.start u v phase) (SegmentField.finish u v phase) x
  let normal := OrthogonalProjection.normal (SegmentField.start u v phase) (SegmentField.finish u v phase) x
  have hIdentity : x i - SegmentField.finish u v phase i = (t - 1) * SegmentField.tangent u v phase i - normal i := by
    dsimp [t, normal, SegmentField.tangent, OrthogonalProjection.normal,
      OrthogonalProjection.projection, OrthogonalProjection.point, OrthogonalProjection.difference]
    ring
  have hProduct : |t - 1| * |SegmentField.tangent u v phase i| ≤ H * (1 / 2) :=
    mul_le_mul hParameter (PhaseCornerField.tangent_coordinate_bound u v phase i) (abs_nonneg _) hH
  rw [hIdentity]
  calc
    _ ≤ |(t - 1) * SegmentField.tangent u v phase i| + |normal i| := abs_sub _ _
    _ = |t - 1| * |SegmentField.tangent u v phase i| + |normal i| := by rw [abs_mul]
    _ ≤ H * (1 / 2) + 3 * h := add_le_add hProduct (normal_coordinate_bound normal h hNonnegative hNormal i)
    _ = _ := by ring

/-- Literal body coordinates of a flattened query. -/
def body {N : ℕ} (x : Fin (3 * N + 1) → ℚ) : Fin 3 → Fin N → ℚ :=
  fun block i => x (SegmentField.coordinateIndex (some (block, i)))

/-- Quantitative geometric localization of the actual start cap, before
any graph or source-exclusion facts are used. -/
theorem startField_vertexTube {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ) (hH : 0 < H) (hPositive : 0 < h)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |startField u v .first x H h i| ≤ ε) :
    RationalJunctions.VertexTube (body x) u (H / 2 + 3 * h) := by
  obtain ⟨hLow, hHigh, hNormal⟩ := taper_approx_localizes u v hne .first x H h
    (OrthogonalProjection.lineParameter (SegmentField.start u v .first) (SegmentField.finish u v .first) x)
    ε hH hPositive hε hAccuracy hSmall
  have hParameter : |OrthogonalProjection.lineParameter (SegmentField.start u v .first)
      (SegmentField.finish u v .first) x| ≤ H := by
    rw [abs_le]
    exact ⟨hLow.le, hHigh.le⟩
  have hBox := start_box u v .first x H h hH.le hPositive.le hParameter hNormal.le
  intro block i
  have h := hBox (SegmentField.coordinateIndex (some (block, i)))
  simpa [body, PhaseAdjacency.vertex, SourceCollar.entrance] using h

/-- Every approximate zero in a non-distinguished source cap is decoded
into an actual solution of the original finite End-of-Line instance. -/
theorem startField_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v)
    (hNoIn : ¬ RoutedEndpoints.HasIncoming E.predecessor E.successor u) (hSource : u ≠ E.source)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hRadius : H / 2 + 3 * h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |startField u v .first x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (body x)) := by
  obtain ⟨hLow, hHigh, hNormal⟩ := taper_approx_localizes u v hEdge.2.2 .first x H h
    (OrthogonalProjection.lineParameter (SegmentField.start u v .first) (SegmentField.finish u v .first) x)
    ε hH hPositive hε hAccuracy hSmall
  have hParameter : |OrthogonalProjection.lineParameter (SegmentField.start u v .first)
      (SegmentField.finish u v .first) x| ≤ H := by
    rw [abs_le]
    exact ⟨hLow.le, hHigh.le⟩
  have hBox := start_box u v .first x H h hH.le hPositive.le hParameter hNormal.le
  have hVertex : RationalJunctions.VertexTube (body x) u (H / 2 + 3 * h) := by
    intro block i
    have h := hBox (SegmentField.coordinateIndex (some (block, i)))
    simpa [body, PhaseAdjacency.vertex, SourceCollar.entrance] using h
  exact RoutedEndpoints.decodeNode_endpoint E (body x) u _ hRadius hVertex hSource
    (Or.inr ⟨PhaseAdjacency.outgoing_of_edge _ _ u v hEdge, hNoIn⟩)

theorem startField_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v)
    (hNoIn : ¬ RoutedEndpoints.HasIncoming E.predecessor E.successor u) (hSource : u ≠ E.source)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hRadius : H / 2 + 3 * h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |startField u v .first x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (body x)) := by
  exact (startField_endpoint E u v hEdge hNoIn hSource x H h ε hH hPositive hRadius hε hAccuracy hSmall).solution

/-- A sink cap likewise decodes a genuine answer. Any sink receiving a
retained edge is already distinct from the promised source; the explicit
inequality keeps this local result usable for unrestricted pointer data. -/
theorem finishField_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v)
    (hNoOut : ¬ RoutedEndpoints.HasOutgoing E.predecessor E.successor v) (hSource : v ≠ E.source)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hRadius : H / 2 + 3 * h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |finishField u v .last x H h i| ≤ ε) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (body x)) := by
  obtain ⟨hLow, hHigh, hNormal⟩ := taper_approx_localizes u v hEdge.2.2 .last x H h
    (1 - OrthogonalProjection.lineParameter (SegmentField.start u v .last) (SegmentField.finish u v .last) x)
    ε hH hPositive hε hAccuracy hSmall
  have hParameter : |OrthogonalProjection.lineParameter (SegmentField.start u v .last)
      (SegmentField.finish u v .last) x - 1| ≤ H := by
    rw [abs_le]
    constructor <;> linarith
  have hBox := finish_box u v .last x H h hH.le hPositive.le hParameter hNormal.le
  have hVertex : RationalJunctions.VertexTube (body x) v (H / 2 + 3 * h) := by
    intro block i
    have h := hBox (SegmentField.coordinateIndex (some (block, i)))
    simpa [body, PhaseAdjacency.vertex, SourceCollar.entrance] using h
  exact RoutedEndpoints.decodeNode_endpoint E (body x) v _ hRadius hVertex hSource
    (Or.inl ⟨PhaseAdjacency.incoming_of_edge _ _ u v hEdge, hNoOut⟩)

theorem finishField_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (u v : Fin N → Bool) (hEdge : IsEdge E.predecessor E.successor u v)
    (hNoOut : ¬ RoutedEndpoints.HasOutgoing E.predecessor E.successor v) (hSource : v ≠ E.source)
    (x : Fin (3 * N + 1) → ℚ) (H h ε : ℚ)
    (hH : 0 < H) (hPositive : 0 < h) (hRadius : H / 2 + 3 * h < 1 / 4)
    (hε : 0 ≤ ε) (hAccuracy : ((3 * N + 1 : ℕ) : ℚ) * ε ^ 2 < 1 / 16)
    (hSmall : ∀ i, |finishField u v .last x H h i| ≤ ε) :
    E.IsSolution (RoutedEndpoints.decodeNode (body x)) := by
  exact (finishField_endpoint E u v hEdge hNoOut hSource x H h ε hH hPositive hRadius hε hAccuracy hSmall).solution

end EndpointCaps
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
