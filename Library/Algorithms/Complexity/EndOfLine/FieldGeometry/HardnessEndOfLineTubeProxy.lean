import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalTubeSearch
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic

/-!
# Executable Lipschitz tube proxies for the routed End-of-Line graph

The proxy projects onto a segment by recovering its parameter from the first
binary coordinate on which the two endpoints differ, then clamps to [0,1].
The projection is nonexpansive in the coordinate sup norm. Taking a finite
maximum of coordinate errors gives a 2-Lipschitz rational tube-distance
proxy, zero on the segment. Its positive tent weight has support entirely
inside the genuine tube and can be found by the six-candidate local search.
Mathlib's absolute-value min/max inequalities supply clamp nonexpansiveness.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace TubeProxy

/-- The ordinary rational clamp; its standard max/min estimates are reused. -/
def clip (t : ℚ) : ℚ := max 0 (min t 1)

theorem clip_bounds (t : ℚ) : 0 ≤ clip t ∧ clip t ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clip_eq (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : clip t = t := by
  simp [clip, min_eq_left ht1, max_eq_right ht0]

/-- This is a direct application of Mathlib's existing min/max estimates. -/
theorem clip_nonexpansive (s t : ℚ) : |clip s - clip t| ≤ |s - t| := by
  have hMin : |min s 1 - min t 1| ≤ |s - t| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (s - t))] using
      abs_min_sub_min_le_max s 1 t 1
  have hMax : |max 0 (min s 1) - max 0 (min t 1)| ≤ |min s 1 - min t 1| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (min s 1 - min t 1))] using
      abs_max_sub_max_le_max 0 (min s 1) 0 (min t 1)
  exact hMax.trans hMin

/-- A literal left-to-right first-difference scan, including equal labels. -/
def firstDifference : (N : ℕ) → (Fin N → Bool) → (Fin N → Bool) → Option (Fin N)
  | 0, _, _ => none
  | N + 1, u, v =>
      if u 0 = v 0 then (firstDifference N (Fin.tail u) (Fin.tail v)).map Fin.succ
      else some 0

/-- The failed scan is exactly equality of the full binary node labels. -/
theorem firstDifference_none_iff (N : ℕ) (u v : Fin N → Bool) :
    firstDifference N u v = none ↔ u = v := by
  induction N with
  | zero =>
      constructor
      · intro _; exact Subsingleton.elim _ _
      · intro _; rfl
  | succ N ih =>
      by_cases hHead : u 0 = v 0
      · rw [firstDifference, if_pos hHead]
        rw [Option.map_eq_none_iff, ih]
        constructor
        · intro hTail
          funext i
          refine Fin.cases hHead (fun j => congrFun hTail j) i
        · intro h
          subst v
          rfl
      · rw [firstDifference, if_neg hHead]
        constructor
        · intro h; cases h
        · intro h; exact False.elim (hHead (congrFun h 0))

/-- Every successful scan index really distinguishes the two endpoint bits. -/
theorem firstDifference_spec (N : ℕ) (u v : Fin N → Bool) (i : Fin N)
    (h : firstDifference N u v = some i) : u i ≠ v i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
      by_cases hHead : u 0 = v 0
      · rw [firstDifference, if_pos hHead] at h
        cases hTail : firstDifference N (Fin.tail u) (Fin.tail v) with
        | none => simp [hTail] at h
        | some j =>
            have hIndex : j.succ = i := by simpa [hTail] using h
            subst i
            exact ih (Fin.tail u) (Fin.tail v) j hTail
      · rw [firstDifference, if_neg hHead] at h
        have hi : (0 : Fin (N + 1)) = i := Option.some.inj h
        subst i
        exact hHead

theorem firstDifference_exists (N : ℕ) (u v : Fin N → Bool) (hne : u ≠ v) :
    ∃ i, firstDifference N u v = some i ∧ u i ≠ v i := by
  cases h : firstDifference N u v with
  | none => exact False.elim (hne ((firstDifference_none_iff N u v).mp h))
  | some i => exact ⟨i, rfl, firstDifference_spec N u v i h⟩

/-- Invert one changing quarter/three-quarter coordinate, then clamp.
No noncomputable selection of a changing coordinate is present. -/
def parameter {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : ℚ :=
  match firstDifference N u v with
  | none => 0
  | some i => clip (if u i then 2 * (3 / 4 - x (RationalTube.movingBlock phase) i)
      else 2 * (x (RationalTube.movingBlock phase) i - 1 / 4))

theorem parameter_bounds {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : 0 ≤ parameter u v phase x ∧ parameter u v phase x ≤ 1 := by
  unfold parameter
  split
  · norm_num
  · exact clip_bounds _

/-- On a nonloop segment the computed parameter is its exact original
parameter, including both endpoints. -/
theorem parameter_on_segment {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    parameter u v phase (RationalTube.point u v phase t) = t := by
  obtain ⟨i, hIndex, hDifferent⟩ := firstDifference_exists N u v hne
  simp only [parameter, hIndex]
  have hMoving : RationalTube.point u v phase t (RationalTube.movingBlock phase) i =
      RationalTube.interpolateBit (u i) (v i) t := by
    cases phase <;> rfl
  rw [hMoving]
  have hInverse : (if u i then 2 * (3 / 4 - RationalTube.interpolateBit (u i) (v i) t)
      else 2 * (RationalTube.interpolateBit (u i) (v i) t - 1 / 4)) = t := by
    cases hu : u i <;> cases hv : v i
    all_goals simp_all [RationalTube.interpolateBit, RationalTube.bit]
    all_goals ring
  rw [hInverse]
  exact clip_eq t ht0 ht1

/-- The recovered parameter is 2-Lipschitz in the finite coordinate sup
norm. Only one coordinate of the query is read after the endpoint scan. -/
theorem parameter_close {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x y : Fin 3 → Fin N → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (hClose : ∀ block i, |x block i - y block i| ≤ ε) :
    |parameter u v phase x - parameter u v phase y| ≤ 2 * ε := by
  unfold parameter
  cases hIndex : firstDifference N u v with
  | none => simp; linarith
  | some i =>
      dsimp only
      split_ifs with hBit
      · apply (clip_nonexpansive _ _).trans
        have hEq : 2 * (3 / 4 - x (RationalTube.movingBlock phase) i) -
            2 * (3 / 4 - y (RationalTube.movingBlock phase) i) =
              -2 * (x (RationalTube.movingBlock phase) i - y (RationalTube.movingBlock phase) i) := by ring
        rw [hEq, abs_mul, show |(-2 : ℚ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left
          (hClose (RationalTube.movingBlock phase) i)
          (by norm_num : (0 : ℚ) ≤ 2)
      · apply (clip_nonexpansive _ _).trans
        have hEq : 2 * (x (RationalTube.movingBlock phase) i - 1 / 4) -
            2 * (y (RationalTube.movingBlock phase) i - 1 / 4) =
              2 * (x (RationalTube.movingBlock phase) i - y (RationalTube.movingBlock phase) i) := by ring
        rw [hEq, abs_mul, show |(2 : ℚ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left
          (hClose (RationalTube.movingBlock phase) i)
          (by norm_num : (0 : ℚ) ≤ 2)

/-- An actual point on the closed segment, computed from the query. -/
def projection {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : Fin 3 → Fin N → ℚ :=
  RationalTube.point u v phase (parameter u v phase x)

@[simp] theorem projection_on_segment {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    projection u v phase (RationalTube.point u v phase t) = RationalTube.point u v phase t := by
  simp only [projection, parameter_on_segment u v hne phase t ht0 ht1]

/-- Interpolated coordinates change at most one half as fast as the
parameter. This identity also includes the constant-coordinate case. -/
theorem interpolate_close (a b : Bool) (s t : ℚ) :
    |RationalTube.interpolateBit a b s - RationalTube.interpolateBit a b t| ≤
      (1 / 2) * |s - t| := by
  have hEq : RationalTube.interpolateBit a b s - RationalTube.interpolateBit a b t =
      (s - t) * (RationalTube.bit b - RationalTube.bit a) := by
    dsimp [RationalTube.interpolateBit]
    ring
  have hBit : |RationalTube.bit b - RationalTube.bit a| ≤ (1 : ℚ) / 2 := by
    cases a <;> cases b <;> norm_num [RationalTube.bit]
  rw [hEq, abs_mul]
  nlinarith [abs_nonneg (s - t)]

/-- Segment projection itself is nonexpansive in the coordinate sup norm. -/
theorem projection_close {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x y : Fin 3 → Fin N → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (hClose : ∀ block i, |x block i - y block i| ≤ ε) :
    ∀ block i, |projection u v phase x block i - projection u v phase y block i| ≤ ε := by
  intro block i
  have hParameter := parameter_close u v phase x y ε hε hClose
  have hMoving := interpolate_close (u i) (v i) (parameter u v phase x) (parameter u v phase y)
  have hCombined : |RationalTube.interpolateBit (u i) (v i) (parameter u v phase x) -
      RationalTube.interpolateBit (u i) (v i) (parameter u v phase y)| ≤ ε := by
    nlinarith
  have hMovingPoint (s : ℚ) :
      RationalTube.point u v phase s (RationalTube.movingBlock phase) i =
        RationalTube.interpolateBit (u i) (v i) s := by
    cases phase <;> rfl
  by_cases hBlock : block = RationalTube.movingBlock phase
  · subst block
    simpa only [projection, hMovingPoint] using hCombined
  · have hFixedPoint (s : ℚ) :
        RationalTube.point u v phase s block i = RationalTube.point u v phase 0 block i := by
      cases phase <;> fin_cases block <;>
        first | rfl | exact False.elim (hBlock rfl)
    simpa only [projection, hFixedPoint, sub_self, abs_zero] using hε

/-- At most 3N coordinate errors are materialized by the local proxy. -/
def errors {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : List ℚ :=
  (List.finRange 3).flatMap (fun block => (List.finRange N).map
    (fun i => |x block i - projection u v phase x block i|))

/-- Finite coordinate maximum with zero as its empty-coordinate value. -/
def distance {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : ℚ := RationalTube.lowerFold (errors u v phase x)

/-- The maximum comparison is exactly its 3N coordinate comparisons. -/
theorem distance_le_iff {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) :
    distance u v phase x ≤ r ↔ 0 ≤ r ∧
      ∀ block i, |x block i - projection u v phase x block i| ≤ r := by
  simp [distance, errors, RationalTube.lowerFold_le_iff, List.mem_flatMap]
  intro _
  constructor
  · intro h block i
    exact h _ block i rfl
  · intro h a block i ha
    subst a
    exact h block i

theorem distance_nonnegative {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) : 0 ≤ distance u v phase x :=
  ((distance_le_iff u v phase x _).mp le_rfl).1

theorem coordinate_error_le_distance {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (block : Fin 3) (i : Fin N) :
    |x block i - projection u v phase x block i| ≤ distance u v phase x :=
  ((distance_le_iff u v phase x _).mp le_rfl).2 block i

@[simp] theorem distance_on_segment {N : ℕ} (u v : Fin N → Bool) (hne : u ≠ v)
    (phase : Phase) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distance u v phase (RationalTube.point u v phase t) = 0 := by
  apply le_antisymm
  · apply (distance_le_iff _ _ _ _ _).mpr
    constructor
    · exact le_rfl
    · intro block i
      rw [projection_on_segment u v hne phase t ht0 ht1]
      simp
  · exact distance_nonnegative _ _ _ _

/-- The proxy distance is 2-Lipschitz, independently of coordinate count. -/
theorem distance_close {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x y : Fin 3 → Fin N → ℚ) (ε : ℚ) (hε : 0 ≤ ε)
    (hClose : ∀ block i, |x block i - y block i| ≤ ε) :
    |distance u v phase x - distance u v phase y| ≤ 2 * ε := by
  have hProj := projection_close u v phase x y ε hε hClose
  have hOne (a b : Fin 3 → Fin N → ℚ)
      (hAB : ∀ block i, |a block i - b block i| ≤ ε)
      (hProjection : ∀ block i,
        |projection u v phase a block i - projection u v phase b block i| ≤ ε) :
      distance u v phase a ≤ distance u v phase b + 2 * ε := by
    apply (distance_le_iff u v phase a _).mpr
    refine ⟨add_nonneg (distance_nonnegative u v phase b)
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hε), ?_⟩
    intro block i
    have hError := coordinate_error_le_distance u v phase b block i
    have hFirst := abs_sub_le (a block i) (b block i)
      (projection u v phase a block i)
    have hSecond := abs_sub_le (b block i)
      (projection u v phase b block i) (projection u v phase a block i)
    have hProjectionReverse :
        |projection u v phase b block i - projection u v phase a block i| ≤ ε := by
      rw [abs_sub_comm]
      exact hProjection block i
    linarith only [hFirst, hSecond, hError, hAB block i, hProjectionReverse]
  rw [abs_le]
  constructor
  · have hYX := hOne y x
      (fun block i => by simpa only [abs_sub_comm] using hClose block i)
      (fun block i => by simpa only [abs_sub_comm] using hProj block i)
    linarith only [hYX]
  · have hXY := hOne x y hClose hProj
    linarith only [hXY]

/-- Continuous tent weight with support inside the true radius-r tube. -/
def weight {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) : ℚ := max 0 (r - distance u v phase x)

theorem weight_nonnegative {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) : 0 ≤ weight u v phase x r := le_max_left _ _

theorem weight_pos_iff {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) :
    0 < weight u v phase x r ↔ distance u v phase x < r := by
  simp [weight, lt_max_iff]

/-- A positive weight supplies the computed actual segment parameter. -/
theorem positive_weight_tube {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x : Fin 3 → Fin N → ℚ) (r : ℚ) (h : 0 < weight u v phase x r) :
    0 ≤ parameter u v phase x ∧ parameter u v phase x ≤ 1 ∧
      ∀ block i, |x block i - RationalTube.point u v phase (parameter u v phase x) block i| < r := by
  refine ⟨(parameter_bounds u v phase x).1, (parameter_bounds u v phase x).2, ?_⟩
  intro block i
  exact (coordinate_error_le_distance u v phase x block i).trans_lt
    ((weight_pos_iff u v phase x r).mp h)

/-- The tent weight is 2-Lipschitz by the same standard max estimate. -/
theorem weight_close {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (x y : Fin 3 → Fin N → ℚ) (r ε : ℚ) (hε : 0 ≤ ε)
    (hClose : ∀ block i, |x block i - y block i| ≤ ε) :
    |weight u v phase x r - weight u v phase y r| ≤ 2 * ε := by
  have hMax : |weight u v phase x r - weight u v phase y r| ≤
      |(r - distance u v phase x) - (r - distance u v phase y)| := by
    simpa [weight] using abs_max_sub_max_le_max 0 (r - distance u v phase x)
      0 (r - distance u v phase y)
  have hAbs : |(r - distance u v phase x) - (r - distance u v phase y)| =
      |distance u v phase x - distance u v phase y| := by
    rw [show (r - distance u v phase x) - (r - distance u v phase y) =
      -(distance u v phase x - distance u v phase y) by ring, abs_neg]
  rw [hAbs] at hMax
  exact hMax.trans (distance_close u v phase x y ε hε hClose)

end TubeProxy
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
