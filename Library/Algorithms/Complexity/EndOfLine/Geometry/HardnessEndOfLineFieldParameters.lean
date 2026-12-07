import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalBoundary
import Mathlib.Tactic

/-!
# Fixed rational widths and explicit inverse-polynomial EOL accuracy

This is the concrete parameter choice shared by the field evaluator and
its StrongSperner source compiler: cut width 1/100, shell width 1/10000,
and dimension 3N+1. The actual global field has the required inward cube
boundary and every coordinatewise approximate zero at the explicit
accuracy below decodes a genuine EOL solution. The missing mesh theorem
still needs the final global Lipschitz constant; no source-hardness claim
is made from these two properties alone.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace FieldParameters

open ThreeShellField

def cutWidth : ℚ := 1 / 100

def shellWidth : ℚ := 1 / 10000

def dimension (N : ℕ) : ℕ := 3 * N + 1

def field {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (dimension N) → ℚ) : Fin (dimension N) → ℚ :=
  SourcePatchedGlobalField.field E x cutWidth shellWidth

/-- An explicit inverse-polynomial rational accuracy, rather than a
noncomputably selected sufficiently small epsilon. -/
def accuracy (N : ℕ) : ℚ :=
  EntranceBoundaryPatch.gap (EntranceBoundaryPatch.heightSpeed N) / (4 * (dimension N : ℚ))

theorem dimension_one_le (N : ℕ) : (1 : ℚ) ≤ (dimension N : ℕ) := by
  unfold dimension
  exact_mod_cast (show 1 ≤ 3 * N + 1 by omega)

theorem accuracy_positive (N : ℕ) : 0 < accuracy N := by
  have hGap := EntranceBoundaryPatch.gap_positive _ (EntranceBoundaryPatch.heightSpeed_lower N)
  have hD := dimension_one_le N
  unfold accuracy
  positivity

/-- The concrete accuracy lies strictly below both the ordinary shell
gap and the lower-boundary inverse-polynomial gap after dimension loss. -/
theorem accuracy_squared_bound (N : ℕ) :
    (dimension N : ℚ) * accuracy N ^ 2 < SourcePatchedGlobalField.squaredGap N := by
  let D : ℚ := dimension N
  let g := EntranceBoundaryPatch.gap (EntranceBoundaryPatch.heightSpeed N)
  have hD : 1 ≤ D := dimension_one_le N
  have hDPositive : 0 < D := by linarith
  have hGPositive : 0 < g := EntranceBoundaryPatch.gap_positive _ (EntranceBoundaryPatch.heightSpeed_lower N)
  have hGUpper : g ≤ 1 / 8 := EntranceBoundaryPatch.gap_le_eighth _ (EntranceBoundaryPatch.heightSpeed_lower N)
  have hG2 : 0 < g ^ 2 := sq_pos_of_pos hGPositive
  have hG2Upper : g ^ 2 ≤ 1 / 64 := by nlinarith
  have hIdentity : D * (g / (4 * D)) ^ 2 = g ^ 2 / (16 * D) := by
    field_simp [ne_of_gt hDPositive]
    ring
  change D * (g / (4 * D)) ^ 2 < min (1 / 16) (g ^ 2)
  rw [hIdentity]
  apply lt_min
  · apply (div_lt_iff₀ (by positivity : 0 < 16 * D)).mpr
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0 < 16 * D)).mpr
    nlinarith

/-- The exact actual field used by the finite circuit compiler is inward
on every cube face. Every fixed-width side condition is numerical here. -/
theorem inwardOnCube {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N) :
    StrongSpernerDisplacement.InwardOnCube (field E) := by
  apply GlobalBoundary.inwardOnCube E cutWidth shellWidth
  all_goals norm_num [cutWidth, shellWidth, FeatureSupport.radius]

/-- The exact fixed field has a literal deterministic EOL answer decoder
at its explicit inverse-polynomial coordinate accuracy. -/
theorem approximate_zero_endpoint {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (dimension N) → ℚ) (hSmall : ∀ i, |field E x i| ≤ accuracy N) :
    RoutedEndpoints.IsNoninitialEndpoint E (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  apply SourcePatchedGlobalField.approximate_zero_endpoint E x cutWidth shellWidth (accuracy N)
  · norm_num [shellWidth]
  · norm_num [cutWidth, shellWidth]
  · norm_num [cutWidth, shellWidth, FeatureSupport.radius]
  · exact (accuracy_positive N).le
  · exact accuracy_squared_bound N
  · exact hSmall

theorem approximate_zero_solution {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N)
    (x : Fin (dimension N) → ℚ) (hSmall : ∀ i, |field E x i| ≤ accuracy N) :
    E.IsSolution (RoutedEndpoints.decodeNode (EndpointCaps.body x)) := by
  exact (approximate_zero_endpoint E x hSmall).solution

end FieldParameters
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
