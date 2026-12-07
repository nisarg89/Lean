import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryCorrected
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerWordRelation
import Mathlib.Tactic

/-!
# From a Lipschitz inward displacement to unary-grid StrongSperner

The label is the literal coordinate sign of a rational displacement field,
with the already fixed lower/upper boundary convention. Every unit-grid
covering cluster makes every one of its normalized grid points an
L/(M-1)-approximate zero. The proof also handles zero displacement on a
boundary face, where the forced Boolean sign need not equal the raw tie
choice. The answer decoder takes the first actual serialized witness point.
This is the quantitative bridge used by the remaining End-of-Line field
construction, not an assumption that such a field has been constructed.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDisplacement

/-- Rational cube coordinates corresponding to the paper's zero-based grid. -/
def gridPoint {N M : ℕ} (x : Fin N → Fin M) : Fin N → ℚ :=
  fun i => ((x i).val : ℚ) / ((M - 1 : ℕ) : ℚ)

def InUnitCube {N : ℕ} (x : Fin N → ℚ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Coordinate Lipschitz bound in the finite sup norm, restricted to the
unit cube. This form has the exact rational constant used by the mesh. -/
def CoordinateLipschitzOnCube {N : ℕ}
    (F : (Fin N → ℚ) → Fin N → ℚ) (L : ℚ) : Prop :=
  ∀ x y, InUnitCube x → InUnitCube y → ∀ ε : ℚ, 0 ≤ ε →
    (∀ i, |x i - y i| ≤ ε) → ∀ i, |F x i - F y i| ≤ L * ε

/-- Non-strict inward conditions allow genuine zero displacements on a
boundary face; forced StrongSperner tie signs are dealt with explicitly. -/
def InwardOnCube {N : ℕ} (F : (Fin N → ℚ) → Fin N → ℚ) : Prop :=
  (∀ x, InUnitCube x → ∀ i, x i = 0 → 0 ≤ F x i) ∧
    (∀ x, InUnitCube x → ∀ i, x i = 1 → F x i ≤ 0)

/-- Raw positive sign uses the fixed nonnegative tie convention. -/
def rawLabel {N M : ℕ} (F : (Fin N → ℚ) → Fin N → ℚ)
    (x : Fin N → Fin M) (i : Fin N) : Bool := decide (0 ≤ F (gridPoint x) i)

/-- The exact promised grid labeling, including the paper's boundary rules. -/
def label {N M : ℕ} (hM : 2 ≤ M) (F : (Fin N → ℚ) → Fin N → ℚ) :
    StrongSpernerLabel N M := strongSpernerOfRaw hM (rawLabel F)

/-- The mesh denominator is strictly positive under the source promise. -/
theorem denominator_pos {M : ℕ} (hM : 2 ≤ M) : (0 : ℚ) < (M - 1 : ℕ) := by
  exact_mod_cast (show 0 < M - 1 by omega)

theorem gridPoint_in_cube {N M : ℕ} (hM : 2 ≤ M) (x : Fin N → Fin M) :
    InUnitCube (gridPoint x) := by
  intro i
  have hDen := denominator_pos hM
  have hTop : (x i).val ≤ M - 1 := by omega
  have hTopQ : ((x i).val : ℚ) ≤ (M - 1 : ℕ) := by exact_mod_cast hTop
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hDen.le
  · change ((x i).val : ℚ) / (M - 1 : ℕ) ≤ 1
    exact (div_le_one hDen).mpr hTopQ

@[simp] theorem gridPoint_lower {N M : ℕ} (x : Fin N → Fin M) (i : Fin N)
    (h : (x i).val = 0) : gridPoint x i = 0 := by simp [gridPoint, h]

theorem gridPoint_upper {N M : ℕ} (hM : 2 ≤ M)
    (x : Fin N → Fin M) (i : Fin N) (h : (x i).val = M - 1) : gridPoint x i = 1 := by
  simp [gridPoint, h, ne_of_gt (denominator_pos hM)]

/-- A true corrected sign always certifies a nonnegative displacement.
The lower face uses inwardness; the upper face cannot carry this sign. -/
theorem true_sign_nonnegative {N M : ℕ} (hM : 2 ≤ M)
    (F : (Fin N → ℚ) → Fin N → ℚ) (hIn : InwardOnCube F)
    (x : Fin N → Fin M) (i : Fin N) (hSign : (label hM F).label x i = true) :
    0 ≤ F (gridPoint x) i := by
  by_cases hLow : (x i).val = 0
  · exact hIn.1 (gridPoint x) (gridPoint_in_cube hM x) i (gridPoint_lower x i hLow)
  · by_cases hHigh : (x i).val = M - 1
    · have hUpper := (label hM F).upper_boundary x i hHigh
      rw [hUpper] at hSign
      cases hSign
    · simpa [label, strongSpernerOfRaw, strongSpernerCorrectedLabel, hLow, hHigh,
        rawLabel] using hSign

/-- A false corrected sign always certifies a nonpositive displacement.
On the upper face this includes the zero tie case forced by the promise. -/
theorem false_sign_nonpositive {N M : ℕ} (hM : 2 ≤ M)
    (F : (Fin N → ℚ) → Fin N → ℚ) (hIn : InwardOnCube F)
    (x : Fin N → Fin M) (i : Fin N) (hSign : (label hM F).label x i = false) :
    F (gridPoint x) i ≤ 0 := by
  by_cases hLow : (x i).val = 0
  · simp [label, strongSpernerOfRaw, strongSpernerCorrectedLabel, hLow] at hSign
  · by_cases hHigh : (x i).val = M - 1
    · exact hIn.2 (gridPoint x) (gridPoint_in_cube hM x) i (gridPoint_upper hM x i hHigh)
    · have hNot : ¬ 0 ≤ F (gridPoint x) i := by
        simpa [label, strongSpernerOfRaw, strongSpernerCorrectedLabel, hLow, hHigh,
          rawLabel] using hSign
      exact (lt_of_not_ge hNot).le

/-- Unit-grid neighbors normalize to distance at most one mesh width in
every coordinate. Both directions are retained from the manuscript cluster. -/
theorem grid_distance_le {N M : ℕ} (hM : 2 ≤ M)
    (x y : Fin N → Fin M)
    (hClose : ∀ i, (x i).val ≤ (y i).val + 1 ∧ (y i).val ≤ (x i).val + 1) :
    ∀ i, |gridPoint x i - gridPoint y i| ≤ 1 / (M - 1 : ℕ) := by
  intro i
  have hDen := denominator_pos hM
  have hXY : ((x i).val : ℚ) ≤ (y i).val + 1 := by exact_mod_cast (hClose i).1
  have hYX : ((y i).val : ℚ) ≤ (x i).val + 1 := by exact_mod_cast (hClose i).2
  have hDifference : |((x i).val : ℚ) - (y i).val| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  change |((x i).val : ℚ) / (M - 1 : ℕ) - (y i).val / (M - 1 : ℕ)| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hDen]
  exact div_le_div_of_nonneg_right hDifference hDen.le

/-- Every point of an actual StrongSperner covering cluster is an
approximate zero with the exact rational mesh error. No selected sign
witness needs to be returned as a different approximate point. -/
theorem solution_approx_zero {N M K : ℕ} (hM : 2 ≤ M)
    (F : (Fin N → ℚ) → Fin N → ℚ) (L : ℚ)
    (hIn : InwardOnCube F) (hLip : CoordinateLipschitzOnCube F L)
    (points : Fin K → Fin N → Fin M) (hSolution : (label hM F).IsSolution points)
    (k : Fin K) (i : Fin N) :
    |F (gridPoint (points k)) i| ≤ L / (M - 1 : ℕ) := by
  obtain ⟨positive, hPositive⟩ := hSolution.2 i true
  obtain ⟨negative, hNegative⟩ := hSolution.2 i false
  have hPos := true_sign_nonnegative hM F hIn (points positive) i hPositive
  have hNeg := false_sign_nonpositive hM F hIn (points negative) i hNegative
  have hMesh : (0 : ℚ) ≤ 1 / (M - 1 : ℕ) :=
    (one_div_pos.mpr (denominator_pos hM)).le
  have hP := hLip (gridPoint (points k)) (gridPoint (points positive))
    (gridPoint_in_cube hM _) (gridPoint_in_cube hM _) _ hMesh
    (grid_distance_le hM _ _ (hSolution.1 k positive)) i
  have hN := hLip (gridPoint (points k)) (gridPoint (points negative))
    (gridPoint_in_cube hM _) (gridPoint_in_cube hM _) _ hMesh
    (grid_distance_le hM _ _ (hSolution.1 k negative)) i
  rw [abs_le] at hP hN ⊢
  have hError : L * (1 / (M - 1 : ℕ)) = L / (M - 1 : ℕ) := by ring
  rw [hError] at hP hN
  constructor <;> linarith

/-- An explicit sufficiently fine unary mesh gives the desired fixed
approximation accuracy at every returned cluster point. -/
theorem solution_approx_zero_of_mesh {N M K : ℕ} (hM : 2 ≤ M)
    (F : (Fin N → ℚ) → Fin N → ℚ) (L ε : ℚ)
    (hIn : InwardOnCube F) (hLip : CoordinateLipschitzOnCube F L)
    (hMesh : L / (M - 1 : ℕ) ≤ ε)
    (points : Fin K → Fin N → Fin M) (hSolution : (label hM F).IsSolution points)
    (k : Fin K) : ∀ i, |F (gridPoint (points k)) i| ≤ ε := by
  intro i
  exact (solution_approx_zero hM F L hIn hLip points hSolution k i).trans hMesh

/-- Literal deterministic endpoint of the serialized StrongSperner answer:
parse the fixed 2N points and return its first actual normalized point. -/
def firstAnswerPoint {N M : ℕ} (hN : 0 < N) (word : List Bool) :
    Option (Fin N → ℚ) :=
  (decodeStrongSpernerTwoSignAnswerWord N M word).map
    (fun points => gridPoint (points ⟨0, by omega⟩))

/-- Every accepted serialized answer gives an actual approximate zero by
the same fixed parser and first-point decoder. -/
theorem firstAnswerPoint_sound {N M : ℕ} (hN : 0 < N) (hM : 2 ≤ M)
    (F : (Fin N → ℚ) → Fin N → ℚ) (L ε : ℚ)
    (hIn : InwardOnCube F) (hLip : CoordinateLipschitzOnCube F L)
    (hMesh : L / (M - 1 : ℕ) ≤ ε) (word : List Bool)
    (hWord : (label hM F).IsTwoSignAnswerWord word) :
    ∃ x, firstAnswerPoint (M := M) hN word = some x ∧ InUnitCube x ∧ ∀ i, |F x i| ≤ ε := by
  obtain ⟨points, hDecode, hSolution⟩ := hWord
  refine ⟨gridPoint (points ⟨0, by omega⟩), ?_, gridPoint_in_cube hM _, ?_⟩
  · simp [firstAnswerPoint, hDecode]
  · exact solution_approx_zero_of_mesh hM F L ε hIn hLip hMesh points hSolution ⟨0, by omega⟩

end StrongSpernerDisplacement
end FairDivision.FE.Hardness
