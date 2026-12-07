import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineGlobalSelectorContinuity
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldCircuitSoundness
import Algorithms.Complexity.EndOfLine.Mesh.HardnessEndOfLinePolynomialMeshSide
import Mathlib.Tactic

/-!
# A concrete polynomial unary mesh for the actual EOL field circuit

The common global field constant is bounded by 10^30(3N+1)^4. The
coordinate zero accuracy is at least 1/(80(3N+1)^2). We choose the literal
unary side length 2+10^33(3N+1)^6, leaving ample numerical slack. Constants
are deliberately generous: the complexity statement requires polynomial
size, and the field/circuit evaluator itself is unchanged. Every accepted
answer to the resulting actual circuit decodes a genuine EOL solution.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace PolynomialMesh

/-- A closed rational polynomial majorant for the actual field constant. -/
def lipschitzBound (N : ℕ) : ℚ := 10 ^ 30 * (FieldParameters.dimension N : ℚ) ^ 4

theorem lipschitzBound_nonnegative (N : ℕ) : 0 ≤ lipschitzBound N := by unfold lipschitzBound; positivity

/-- Bound every explicit leaf polynomial with one dimension polynomial.
The estimate uses only 1≤D≤D²≤D³≤D⁴; no enumeration size appears. -/
theorem constant_le_lipschitzBound (N : ℕ) :
    GlobalPatternBound.constant N FieldParameters.cutWidth FieldParameters.shellWidth ≤ lipschitzBound N := by
  let d : ℚ := FieldParameters.dimension N
  have hd : 1 ≤ d := FieldParameters.dimension_one_le N
  have hd0 : 0 ≤ d := by linarith
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hd3 : d ^ 2 ≤ d ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hd (sq_nonneg d)
    nlinarith
  have hd4 : d ^ 3 ≤ d ^ 4 := by
    have h := mul_le_mul_of_nonneg_left hd (pow_nonneg hd0 3)
    nlinarith
  have h1 : 1 ≤ d ^ 4 := hd.trans (hd2.trans (hd3.trans hd4))
  have h2 : d ≤ d ^ 4 := hd2.trans (hd3.trans hd4)
  have h3 : d ^ 2 ≤ d ^ 4 := hd3.trans hd4
  have h4 : 0 ≤ d ^ 4 := pow_nonneg hd0 4
  have hSpeed : PhaseCornerField.speed N = d := rfl
  have hRaw : StraightCapLipschitz.rawBound N = 4 * d + 4 := by
    rw [StraightCapLipschitz.rawBound, hSpeed]
  have hPoly : ∀ B : ℚ, ThreeShellBounds.polynomialLipschitzConstant (3 * N + 1) B FieldParameters.shellWidth =
      10002 + 10001000000000 * d * B ^ 2 := by
    intro B
    dsimp [ThreeShellBounds.polynomialLipschitzConstant, FieldParameters.shellWidth]
    change 2 + 1 / (1 / 10000) + 10 * d * B ^ 2 * (1 + 1 / (1 / 10000)) / (1 / 10000) ^ 2 = _
    ring
  have hCornerRaw : WholeCornerLipschitz.rawBound (PhaseCornerField.speed N) FieldParameters.cutWidth =
      1610 * d + 221 / 20 := by
    rw [hSpeed]
    norm_num [WholeCornerLipschitz.rawBound, WholeCornerLipschitz.alphaBound, FieldParameters.cutWidth]
    ring
  have hPrimitive : WholeCornerLipschitz.primitiveConstant (PhaseCornerField.speed N) FieldParameters.cutWidth =
      1288000 * d + 6441 := by
    rw [hSpeed]
    norm_num [WholeCornerLipschitz.primitiveConstant, WholeCornerLipschitz.alphaConstant,
      WholeCornerLipschitz.alphaBound, FieldParameters.cutWidth]
    ring
  have hCoordinate : StraightCapLipschitz.coordinateBound N FieldParameters.shellWidth = 10000 * (4 * d + 4) := by
    rw [StraightCapLipschitz.coordinateBound, hRaw]
    have hDiv : (4 * d + 4) / FieldParameters.shellWidth = 10000 * (4 * d + 4) := by
      norm_num [FieldParameters.shellWidth]
      ring
    rw [hDiv, max_eq_right (by nlinarith)]
  have hStraight : StraightCapLipschitz.straightConstant N FieldParameters.shellWidth ≤ 10 ^ 30 * d ^ 4 := by
    rw [StraightCapLipschitz.straightConstant, hPoly, hRaw]
    norm_num
    nlinarith [h1, h2, h3, hd4, h4]
  have hCap : StraightCapLipschitz.capConstant N FieldParameters.cutWidth FieldParameters.shellWidth ≤ 10 ^ 30 * d ^ 4 := by
    rw [StraightCapLipschitz.capConstant, StraightCapLipschitz.straightConstant, hPoly, hRaw, hCoordinate]
    norm_num [FieldParameters.cutWidth]
    nlinarith [h1, h2, h3, hd4, h4]
  have hCorner : WholeCornerLipschitz.fieldConstant (3 * N + 1) (PhaseCornerField.speed N)
      FieldParameters.cutWidth FieldParameters.shellWidth ≤ 10 ^ 30 * d ^ 4 := by
    rw [WholeCornerLipschitz.fieldConstant, hPoly, hCornerRaw, hPrimitive]
    norm_num
    nlinarith [h1, h2, h3, hd4, h4]
  have hPatch : BoundaryPatchLipschitz.fieldConstant N FieldParameters.shellWidth ≤ 10 ^ 30 * d ^ 4 := by
    rw [BoundaryPatchLipschitz.fieldConstant, BoundaryPatchLipschitz.profileConstant,
      BoundaryPatchLipschitz.rawBound, hPoly, hRaw, EntranceBoundaryPatch.heightSpeed, hSpeed]
    norm_num [FieldParameters.shellWidth]
    nlinarith [h1, h2, h3, hd4, h4]
  change max (BoundaryPatchLipschitz.fieldConstant N FieldParameters.shellWidth)
    (max (WholeCornerLipschitz.fieldConstant (3 * N + 1) (PhaseCornerField.speed N) FieldParameters.cutWidth FieldParameters.shellWidth)
      (max (StraightCapLipschitz.capConstant N FieldParameters.cutWidth FieldParameters.shellWidth)
        (StraightCapLipschitz.straightConstant N FieldParameters.shellWidth))) ≤ 10 ^ 30 * d ^ 4
  exact max_le hPatch (max_le hCorner (max_le hCap hStraight))

/-- The fixed literal field is globally Lipschitz with an explicit closed
polynomial bound, without any topological or machine premises. -/
theorem field_lipschitz {N : ℕ} (E : FairDivision.FE.FiniteEOLInstance N) :
    StrongSpernerDisplacement.CoordinateLipschitzOnCube (FieldParameters.field E) (lipschitzBound N) := by
  intro x y hx hy δ hδ hClose i
  have h := GlobalSelectorContinuity.field_close E x y hx hy FieldParameters.cutWidth FieldParameters.shellWidth δ
    (by norm_num [FieldParameters.shellWidth])
    (by norm_num [FieldParameters.cutWidth, FieldParameters.shellWidth])
    (by norm_num [FieldParameters.cutWidth])
    (by norm_num [FeatureSupport.radius, FieldParameters.cutWidth, FieldParameters.shellWidth])
    (by norm_num [FeatureSupport.radius, FieldParameters.cutWidth, FieldParameters.shellWidth]) hδ hClose i
  exact h.trans (mul_le_mul_of_nonneg_right (constant_le_lipschitzBound N) hδ)

/-- A concrete inverse-quadratic lower bound on the coordinate accuracy. -/
theorem reciprocal_accuracy_le (N : ℕ) :
    1 / (80 * (FieldParameters.dimension N : ℚ) ^ 2) ≤ FieldParameters.accuracy N := by
  let d : ℚ := FieldParameters.dimension N
  have hd : 1 ≤ d := FieldParameters.dimension_one_le N
  have hdPos : 0 < d := by linarith
  have hAccuracy : FieldParameters.accuracy N = 1 / (32 * d * ((4 / 3) * d + 1)) := by
    dsimp [FieldParameters.accuracy, EntranceBoundaryPatch.gap, EntranceBoundaryPatch.heightSpeed]
    change (1 / (8 * ((4 / 3) * d + 1))) / (4 * d) = _
    field_simp
    ring
  rw [hAccuracy]
  change 1 / (80 * d ^ 2) ≤ 1 / (32 * d * ((4 / 3) * d + 1))
  apply (div_le_div_iff₀ (by positivity : 0 < 80 * d ^ 2) (by positivity : 0 < 32 * d * ((4 / 3) * d + 1))).mpr
  have hdSquare : d ≤ d ^ 2 := by nlinarith
  nlinarith

/-- The exact natural subtraction in the grid denominator has no edge case. -/
theorem sideLength_sub_one_cast (N : ℕ) :
    ((sideLength N - 1 : ℕ) : ℚ) = 1 + 10 ^ 33 * (FieldParameters.dimension N : ℚ) ^ 6 := by
  have hNat : sideLength N - 1 = 1 + 10 ^ 33 * (FieldParameters.dimension N) ^ 6 := by
    unfold sideLength
    omega
  rw [hNat]
  push_cast
  ring

/-- The chosen unary grid side length meets the literal mesh inequality. -/
theorem mesh_bound (N : ℕ) :
    lipschitzBound N / ((sideLength N - 1 : ℕ) : ℚ) ≤ FieldParameters.accuracy N := by
  apply le_trans _ (reciprocal_accuracy_le N)
  rw [sideLength_sub_one_cast, lipschitzBound]
  let d : ℚ := FieldParameters.dimension N
  have hd : 1 ≤ d := FieldParameters.dimension_one_le N
  have hdPos : 0 < d := by linarith
  change (10 ^ 30 * d ^ 4) / (1 + 10 ^ 33 * d ^ 6) ≤ 1 / (80 * d ^ 2)
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + 10 ^ 33 * d ^ 6) (by positivity : 0 < 80 * d ^ 2)).mpr
  have h6 : 0 ≤ d ^ 6 := pow_nonneg hdPos.le 6
  norm_num
  nlinarith

/-- The unary side length is itself one fixed natural polynomial. -/
theorem sideLength_polynomial (N : ℕ) :
    sideLength N = 2 + 10 ^ 33 * (3 * N + 1) ^ 6 := rfl

/-- Final geometric source reduction: the actual finite Boolean circuit
has a polynomial unary side length, and every accepted serialized answer
is decoded by the fixed parser/rounding routine to a genuine EOL solution. -/
theorem every_circuit_answer_sound {N gs gp : ℕ}
    (C : EOLCircuitPair N gs gp) (E : FairDivision.FE.FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (word : List Bool)
    (hAnswer : ((FieldProgram.fieldCircuit C E.source (sideLength N)).promisedLabel (sideLength_two_le N)).IsTwoSignAnswerWord word) :
    ∃ v, FieldProgram.decodeCircuitAnswer N (sideLength N) word = some v ∧ E.IsSolution v := by
  exact FieldProgram.every_fieldCircuit_answer_sound C E hP hS (sideLength_two_le N)
    (lipschitzBound N) (field_lipschitz E) (mesh_bound N) word hAnswer


/-- Canonical EOL soundness keeps exclusive retained degree one. -/
theorem every_circuit_answer_endpoint {N gs gp : ℕ}
    (C : EOLCircuitPair N gs gp) (E : FairDivision.FE.FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (word : List Bool)
    (hAnswer : ((FieldProgram.fieldCircuit C E.source (sideLength N)).promisedLabel (sideLength_two_le N)).IsTwoSignAnswerWord word) :
    ∃ v, FieldProgram.decodeCircuitAnswer N (sideLength N) word = some v ∧ RoutedEndpoints.IsNoninitialEndpoint E v := by
  exact FieldProgram.every_fieldCircuit_answer_endpoint C E hP hS (sideLength_two_le N)
    (lipschitzBound N) (field_lipschitz E) (mesh_bound N) word hAnswer

end PolynomialMesh
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
