import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.StandardForm.StandardFormUniformGramGap
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerMeshScale

/-!
# A uniform Sperner mesh from the integer Gram LP gap

The mesh denominator depends only on the LP row count and original integer
coefficient bound, not on queried simplex coordinates or selected witness
regions. This is the quantitative choice in computational KKM; constructing
and traversing the triangulation remains separate.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Uniform denominator from the basic integer-LP Gram system. -/
def gramGapDenominator (r B : ℕ) : ℕ :=
  r.factorial * (r * B ^ 2 + 1) ^ r

/-- A positive integer denominator even for empty LP systems. -/
theorem gramGapDenominator_pos (r B : ℕ) :
    0 < gramGapDenominator r B := by
  unfold gramGapDenominator
  positivity

/-- The chosen power-of-two mesh is strictly finer than the positive
basic-solution coordinate gap. -/
theorem gramSpernerMesh_below_gap (n r B : ℕ) :
    (2 * (n : ℚ)) /
      (spernerMeshScale n (gramGapDenominator r B) : ℚ) <
      1 / (gramGapDenominator r B : ℚ) :=
  spernerMeshScale_below_gap n (gramGapDenominator r B)
    (gramGapDenominator_pos r B)

/-- The power-of-two mesh has polynomial binary length in the row count,
number of labels, and coefficient bit length. -/
theorem natSize_gramSpernerMesh_le (n r B : ℕ) :
    Nat.size (spernerMeshScale n (gramGapDenominator r B)) ≤
      6 + Nat.size n +
        r * (r + (2 + Nat.size r + 2 * Nat.size B)) := by
  have hsize := spernerMeshScale_size n (gramGapDenominator r B)
  have hmul₁ := natSize_mul_le (4 * n) (gramGapDenominator r B)
  have hmul₂ := natSize_mul_le 4 n
  have hD := natSize_uniformGramDenominator_le r B
  dsimp [gramGapDenominator] at hsize hmul₁ hD ⊢
  have hsize4 : Nat.size 4 = 3 := by decide
  rw [hsize4] at hmul₂
  omega

end FairDivision.FE
