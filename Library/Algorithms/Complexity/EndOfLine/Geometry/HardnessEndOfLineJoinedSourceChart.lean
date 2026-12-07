import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineWholePatchedPhaseLipschitz
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineBoundaryPatchLipschitz
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffineTubeTests
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineEntranceCutGluing
import Mathlib.Tactic

/-!
# A single whole-cube chart for the entrance and first source phase

The source's first phase itself agrees with the incoming vertical field on
its entire incoming cut plane. This strengthens the selected-field handoff:
no active-route or nondefault premise is needed. Gluing that phase to the
literal lower boundary patch gives one globally Lipschitz chart covering
the distinguished entrance.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace JoinedSourceChart

/-- The retained first edge is fixed by the promised EOL source. -/
theorem firstEdge {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N) :
    IsEdge E.predecessor E.successor E.source (E.successor E.source) :=
  RoutedEndpoints.source_hasOutgoing E.predecessor E.successor E.source E.sourceMoves E.firstEdgeValid

/-- The first source phase agrees with the entrance on the whole incoming
cut, even if both fields are in their outer default shell. -/
theorem sourcePhase_at_cut {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) (hPositive : 0 < h) (hGap : 24 * h ≤ H)
    (hHeight : x 0 = SourcePatchedGlobalField.entranceCut H) :
    SourcePatchedGlobalField.phaseField E E.source (E.successor E.source) .first x H h =
      EntranceField.field E.source x h := by
  by_cases hStart : RoutedPhaseField.parameter E.source (E.successor E.source) .first x < H
  · rw [SourcePatchedGlobalField.phaseField, if_pos ⟨rfl, rfl, hStart⟩]
    apply EntranceField.corner_incoming_interface E.source (E.successor E.source) x H h
      (EntranceCutGluing.incomingOffset_at_cut E.source x H hHeight)
    have hVertex : EntranceField.finish E.source =
        SegmentField.start E.source (E.successor E.source) .first := by simp [EntranceField.finish]
    rw [hVertex]
    change 0 < H - RoutedPhaseField.parameter E.source (E.successor E.source) .first x
    linarith
  · have hEntrance : EntranceField.field E.source x h = SegmentField.defaultVector N := by
      by_contra hActive
      have hSmall := EntranceCutGluing.first_parameter_small E.source (E.successor E.source)
        (firstEdge E).2.2 x h hPositive hActive
      have hUpper := (le_abs_self (RoutedPhaseField.parameter E.source (E.successor E.source) .first x)).trans hSmall
      exact hStart (by linarith)
    rw [SourcePatchedGlobalField.phaseField, if_neg (by simpa using hStart)]
    rw [EntranceCutGluing.ordinary_default_at_cut E.predecessor E.successor E.source
      (E.successor E.source) .first x H h hPositive hGap hHeight, hEntrance]

/-- The literal source chart uses the same height test as the global field. -/
def field {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ) : Fin (3 * N + 1) → ℚ :=
  if x 0 ≤ SourcePatchedGlobalField.entranceCut H then EntranceBoundaryPatch.field E.source x h
  else SourcePatchedGlobalField.phaseField E E.source (E.successor E.source) .first x H h

def constant (N : ℕ) (H h : ℚ) : ℚ :=
  max (BoundaryPatchLipschitz.fieldConstant N h) (WholePhaseLipschitz.constant N H h)

/-- The special entrance is now represented by one whole-cube Lipschitz
chart; the constant has no dependence on graph size or route enumeration. -/
theorem field_close {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x y : Fin (3 * N + 1) → ℚ) (hx : StrongSpernerDisplacement.InUnitCube x)
    (hy : StrongSpernerDisplacement.InUnitCube y) (H h δ : ℚ)
    (hPositive : 0 < h) (hGap : 24 * h ≤ H) (hWidth : 2 * H ≤ 1)
    (hδ : 0 ≤ δ) (hClose : ∀ i, |x i - y i| ≤ δ) (i : Fin (3 * N + 1)) :
    |field E x H h i - field E y H h i| ≤ constant N H h * δ := by
  let cut := AffineTubeTests.sub (AffineTubeTests.coordinate (0 : Fin (3 * N + 1)))
    (AffineTubeTests.constant (SourcePatchedGlobalField.entranceCut H))
  have hCut : ∀ z : Fin (3 * N + 1) → ℚ, cut.eval z = z 0 - SourcePatchedGlobalField.entranceCut H := by
    intro z
    simp [cut]
  have hGlue := RationalHyperplaneGluing.piecewise_close cut
    (fun z => EntranceBoundaryPatch.field E.source z h)
    (fun z => SourcePatchedGlobalField.phaseField E E.source (E.successor E.source) .first z H h)
    (constant N H h)
    (by
      intro a b ha hb _ _ ε hε hab j
      exact (BoundaryPatchLipschitz.field_close E.source a b ha hb h ε hPositive hε hab j).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε))
    (by
      intro a b ha hb _ _ ε hε hab j
      exact (WholePatchedPhaseLipschitz.phaseField_close E E.source (E.successor E.source) (firstEdge E)
        .first a b ha hb H h ε hPositive hGap hWidth hε hab j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε))
    (by
      intro z _ hz
      have hHeight : z 0 = SourcePatchedGlobalField.entranceCut H := by rw [hCut] at hz; linarith
      rw [EntranceCutGluing.boundaryPatch_eq_entrance_at_cut E.source z H h (by linarith) hHeight]
      exact (sourcePhase_at_cut E z H h hPositive hGap hHeight).symm)
    x y hx hy δ hδ hClose i
  simpa only [field, ite_apply, hCut, sub_nonpos] using hGlue

/-- Below the incoming source cut, the global field is exactly this chart. -/
theorem global_eq_below {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (3 * N + 1) → ℚ) (H h : ℚ)
    (hHeight : x 0 ≤ SourcePatchedGlobalField.entranceCut H) :
    SourcePatchedGlobalField.field E x H h = field E x H h := by
  simp [SourcePatchedGlobalField.field, field, hHeight]

end JoinedSourceChart
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
