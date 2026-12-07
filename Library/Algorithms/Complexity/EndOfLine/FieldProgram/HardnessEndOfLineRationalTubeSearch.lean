import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineCubicalLocalDecoder
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Exact rational local tests for the three-block routed segments

A segment-tube membership test does not search over real parameters. Every
moving coordinate gives one rational lower and upper parameter bound. Two
linear folds select the largest lower bound and the smallest upper bound.
Their comparison, together with the fixed-coordinate tests, decides exactly
whether the closed tube meets the segment. The largest lower bound is an
explicit rational witness. This is the finite local geometry used by the
remaining End-of-Line source coloring, rather than an assumed path oracle.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace RationalTube

/-- Exact rational quarter/three-quarter position of one binary bit. -/
def bit (b : Bool) : ℚ := if b then 3 / 4 else 1 / 4

def interpolateBit (a b : Bool) (t : ℚ) : ℚ := (1 - t) * bit a + t * bit b

/-- The moving coordinate of a segment has either slope zero, one half,
or minus one half. The nonzero slopes yield explicit parameter bounds. -/
def coordinateLower (a b : Bool) (x r : ℚ) : ℚ :=
  if a = b then 0 else if b then 2 * (x - 1 / 4 - r) else 2 * (3 / 4 - x - r)

def coordinateUpper (a b : Bool) (x r : ℚ) : ℚ :=
  if a = b then 1 else if b then 2 * (x - 1 / 4 + r) else 2 * (3 / 4 - x + r)

/-- A constant moving-block coordinate gives a distance constraint rather
than a parameter constraint. -/
def constantCompatible (a b : Bool) (x r : ℚ) : Prop :=
  a = b → |x - bit a| ≤ r

instance constantCompatible_decidable (a b : Bool) (x r : ℚ) :
    Decidable (constantCompatible a b x r) := inferInstanceAs (Decidable (a = b → _))

/-- The complete one-coordinate reduction to interval arithmetic. -/
theorem coordinate_fit_iff (a b : Bool) (x r t : ℚ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |x - interpolateBit a b t| ≤ r ↔
      constantCompatible a b x r ∧ coordinateLower a b x r ≤ t ∧
        t ≤ coordinateUpper a b x r := by
  cases a <;> cases b
  · have h : interpolateBit false false t = 1 / 4 := by
      simp only [interpolateBit, bit, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [h]
    simp [constantCompatible, coordinateLower, coordinateUpper, bit, ht0, ht1]
  · change |x - ((1 - t) * (1 / 4) + t * (3 / 4))| ≤ r ↔
      (false = true → |x - (1 / 4)| ≤ r) ∧
        2 * (x - 1 / 4 - r) ≤ t ∧ t ≤ 2 * (x - 1 / 4 + r)
    simp only [Bool.false_eq_true, false_implies, true_and, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  · change |x - ((1 - t) * (3 / 4) + t * (1 / 4))| ≤ r ↔
      (true = false → |x - (3 / 4)| ≤ r) ∧
        2 * (3 / 4 - x - r) ≤ t ∧ t ≤ 2 * (3 / 4 - x + r)
    simp only [Bool.true_eq_false, false_implies, true_and, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  · have h : interpolateBit true true t = 3 / 4 := by
      simp only [interpolateBit, bit, ↓reduceIte]
      ring
    rw [h]
    simp [constantCompatible, coordinateLower, coordinateUpper, bit, ht0, ht1]

/-- Largest of finitely many lower bounds, retaining the segment start. -/
def lowerFold : List ℚ → ℚ := List.foldr max 0

/-- Smallest of finitely many upper bounds, retaining the segment end. -/
def upperFold : List ℚ → ℚ := List.foldr min 1

theorem lowerFold_le_iff (xs : List ℚ) (t : ℚ) :
    lowerFold xs ≤ t ↔ 0 ≤ t ∧ ∀ a ∈ xs, a ≤ t := by
  induction xs with
  | nil => simp [lowerFold]
  | cons a xs ih =>
      simp only [lowerFold, List.foldr_cons, max_le_iff] at *
      rw [ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

theorem le_upperFold_iff (xs : List ℚ) (t : ℚ) :
    t ≤ upperFold xs ↔ t ≤ 1 ∧ ∀ a ∈ xs, t ≤ a := by
  induction xs with
  | nil => simp [upperFold]
  | cons a xs ih =>
      simp only [upperFold, List.foldr_cons, le_min_iff] at *
      rw [ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- Rational form of the interior three-block edge embedding. -/
def point {N : ℕ} (u v : Fin N → Bool) : Phase → ℚ → Fin 3 → Fin N → ℚ
  | .first, t => Fin.cases (fun i => bit (u i))
      (Fin.cases (fun i => bit (u i)) (fun _ i => interpolateBit (u i) (v i) t))
  | .middle, t => Fin.cases (fun i => bit (u i))
      (Fin.cases (fun i => interpolateBit (u i) (v i) t) (fun _ i => bit (v i)))
  | .last, t => Fin.cases (fun i => interpolateBit (u i) (v i) t)
      (Fin.cases (fun i => bit (v i)) (fun _ i => bit (v i)))

/-- The three successive phases move the third, second and first blocks. -/
def movingBlock : Phase → Fin 3 | .first => 2 | .middle => 1 | .last => 0

/-- Fixed-coordinate constraints use the start of the phase; the moving
block is excluded, so this does not select any parameter value. -/
def FixedFits {N : ℕ} (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool)
    (phase : Phase) (r : ℚ) : Prop :=
  ∀ block i, block ≠ movingBlock phase → |x block i - point u v phase 0 block i| ≤ r

/-- The finite closed tube is expressed in the coordinate sup norm. -/
def ClosedTube {N : ℕ} (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool)
    (phase : Phase) (r t : ℚ) : Prop :=
  ∀ block i, |x block i - point u v phase t block i| ≤ r

/-- Separating the fixed and moving coordinates is exact for each of the
three segment phases, including the zero-dimensional empty-coordinate case. -/
theorem closedTube_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r t : ℚ) :
    ClosedTube x u v phase r t ↔ FixedFits x u v phase r ∧
      ∀ i, |x (movingBlock phase) i - interpolateBit (u i) (v i) t| ≤ r := by
  have hFixedPoint : ∀ block i, block ≠ movingBlock phase →
      point u v phase t block i = point u v phase 0 block i := by
    intro block i hBlock
    cases phase <;> fin_cases block <;>
      first | rfl | exact False.elim (hBlock rfl)
  have hMovingPoint : ∀ i,
      point u v phase t (movingBlock phase) i = interpolateBit (u i) (v i) t := by
    intro i
    cases phase <;> rfl
  constructor
  · intro h
    constructor
    · intro block i hBlock
      change |x block i - point u v phase 0 block i| ≤ r
      rw [← hFixedPoint block i hBlock]
      exact h block i
    · intro i
      have hi := h (movingBlock phase) i
      change |x (movingBlock phase) i - point u v phase t (movingBlock phase) i| ≤ r at hi
      simpa only [hMovingPoint i] using hi
  · rintro ⟨hFixed, hMoving⟩ block i
    change |x block i - point u v phase t block i| ≤ r
    by_cases hBlock : block = movingBlock phase
    · subst block
      rw [hMovingPoint i]
      exact hMoving i
    · rw [hFixedPoint block i hBlock]
      exact hFixed block i hBlock

/-- Lower and upper parameter lists have exactly N entries. -/
def lowerList {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : List ℚ :=
  (List.finRange N).map (fun i => coordinateLower (u i) (v i) (x (movingBlock phase) i) r)

def upperList {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : List ℚ :=
  (List.finRange N).map (fun i => coordinateUpper (u i) (v i) (x (movingBlock phase) i) r)

def lower {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : ℚ :=
  lowerFold (lowerList x u v phase r)

def upper {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : ℚ :=
  upperFold (upperList x u v phase r)

theorem lower_le_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r t : ℚ) :
    lower x u v phase r ≤ t ↔ 0 ≤ t ∧
      ∀ i, coordinateLower (u i) (v i) (x (movingBlock phase) i) r ≤ t := by
  simp [lower, lowerList, lowerFold_le_iff]

theorem le_upper_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r t : ℚ) :
    t ≤ upper x u v phase r ↔ t ≤ 1 ∧
      ∀ i, t ≤ coordinateUpper (u i) (v i) (x (movingBlock phase) i) r := by
  simp [upper, upperList, le_upperFold_iff]

/-- The exact finite, rational membership test. All quantifiers range over
3N or N coordinates; there is no search over t or over graph vertices. -/
def Fits {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : Prop :=
  FixedFits x u v phase r ∧
    (∀ i, constantCompatible (u i) (v i) (x (movingBlock phase) i) r) ∧
    lower x u v phase r ≤ upper x u v phase r

instance fitsDecidable {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : Decidable (Fits x u v phase r) := by
  unfold Fits FixedFits
  infer_instance

/-- The finite interval comparison exactly decides whether the closed
radius-r tube meets the segment with parameter in [0,1]. -/
theorem fits_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    Fits x u v phase r ↔ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ClosedTube x u v phase r t := by
  constructor
  · rintro ⟨hFixed, hConstant, hInterval⟩
    let t := lower x u v phase r
    have hLower := (lower_le_iff x u v phase r t).mp le_rfl
    have hUpper := (le_upper_iff x u v phase r t).mp hInterval
    refine ⟨t, hLower.1, hUpper.1, (closedTube_iff x u v phase r t).mpr ⟨hFixed, ?_⟩⟩
    intro i
    exact (coordinate_fit_iff (u i) (v i) (x (movingBlock phase) i) r t
      hLower.1 hUpper.1).mpr ⟨hConstant i, hLower.2 i, hUpper.2 i⟩
  · rintro ⟨t, ht0, ht1, hTube⟩
    obtain ⟨hFixed, hMoving⟩ := (closedTube_iff x u v phase r t).mp hTube
    have hCoordinate := fun i => (coordinate_fit_iff (u i) (v i)
      (x (movingBlock phase) i) r t ht0 ht1).mp (hMoving i)
    have hLower : lower x u v phase r ≤ t :=
      (lower_le_iff x u v phase r t).mpr ⟨ht0, fun i => (hCoordinate i).2.1⟩
    have hUpper : t ≤ upper x u v phase r :=
      (le_upper_iff x u v phase r t).mpr ⟨ht1, fun i => (hCoordinate i).2.2⟩
    exact ⟨hFixed, fun i => (hCoordinate i).1, hLower.trans hUpper⟩

/-- On success the rational lower-bound fold itself is a geometric
witness; later finite programs can therefore retain that exact parameter. -/
theorem lower_witness {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) (h : Fits x u v phase r) :
    0 ≤ lower x u v phase r ∧ lower x u v phase r ≤ 1 ∧
      ClosedTube x u v phase r (lower x u v phase r) := by
  have hLower := (lower_le_iff x u v phase r (lower x u v phase r)).mp le_rfl
  have hUpper := (le_upper_iff x u v phase r (lower x u v phase r)).mp h.2.2
  refine ⟨hLower.1, hUpper.1, (closedTube_iff x u v phase r _).mpr ⟨h.1, ?_⟩⟩
  intro i
  exact (coordinate_fit_iff (u i) (v i) (x (movingBlock phase) i) r _
    hLower.1 hUpper.1).mpr ⟨h.2.1 i, hLower.2 i, hUpper.2 i⟩

/-- Literal Boolean result of the finite test. -/
def test {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : Bool := decide (Fits x u v phase r)

@[simp] theorem test_eq_true_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    test x u v phase r = true ↔
      ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ClosedTube x u v phase r t := by
  simp only [test, decide_eq_true_eq]
  exact fits_iff x u v phase r

@[simp] theorem boundLists_length {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    (lowerList x u v phase r).length = N ∧ (upperList x u v phase r).length = N := by
  simp [lowerList, upperList]

/-- The rational geometry is exactly the previously proved real embedding. -/
theorem point_cast {N : ℕ} (u v : Fin N → Bool) (phase : Phase)
    (t : ℚ) (block : Fin 3) (i : Fin N) :
    (point u v phase t block i : ℝ) = interiorEdgePoint u v phase (t : ℝ) block i := by
  have hBit (w : Fin N → Bool) :
      (bit (w i) : ℝ) = 1 / 4 + bitPoint w i / 2 := by
    cases hw : w i <;> norm_num [bit, bitPoint, hw]
  have hInterpolate : (interpolateBit (u i) (v i) t : ℝ) =
      1 / 4 + interpolate u v (t : ℝ) i / 2 := by
    cases hu : u i <;> cases hv : v i
    all_goals simp [interpolateBit, bit, interpolate, bitPoint, hu, hv]
    all_goals ring
  cases phase <;> fin_cases block
  all_goals first | exact hBit u | exact hBit v | exact hInterpolate

/-- The finite rational test produces an actual real segment witness. -/
theorem real_witness_of_test {N : ℕ} (x : Fin 3 → Fin N → ℚ)
    (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (h : test x u v phase r = true) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ block i,
      |(x block i : ℝ) - interiorEdgePoint u v phase (t : ℝ) block i| ≤ (r : ℝ) := by
  obtain ⟨t, ht0, ht1, hTube⟩ := (test_eq_true_iff x u v phase r).mp h
  refine ⟨t, ht0, ht1, ?_⟩
  intro block i
  rw [← point_cast]
  exact_mod_cast hTube block i

end RationalTube
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
