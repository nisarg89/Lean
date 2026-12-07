import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldParameters

/-! The literal polynomial unary mesh used by both the source generator
and the analytical mesh certificate. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PolynomialMesh

/-- Literal numerical side length; its unary representation is polynomial. -/
def sideLength (N : ℕ) : ℕ := 2 + 10 ^ 33 * (FieldParameters.dimension N) ^ 6

theorem sideLength_two_le (N : ℕ) : 2 ≤ sideLength N := by unfold sideLength; omega

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.PolynomialMesh
