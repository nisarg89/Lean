import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineAffineSelectorModel
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineRationalHyperplaneGluing
import Mathlib.Tactic

/-!
# The exact rational tube test is a finite conjunction of affine tests

The max-lower/min-upper interval comparison is expanded into lower≤1,
0≤upper, and all lower≤upper comparisons. Fixed and constant moving
coordinates contribute their two signed coordinate inequalities. Each
actual comparison is represented by an explicit rational affine form.
This is a proof-only expansion of the unchanged linear-fold tube routine;
it is used to apply finite affine Lipschitz gluing, not by the evaluator.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace AffineTubeTests

open RationalHyperplaneGluing ThreeShellField

/-- Affine forms reuse the existing exact rational cut representation. -/
def constant {D : ℕ} (q : ℚ) : Cut D := ⟨fun _ => 0, q⟩

def coordinate {D : ℕ} (index : Fin D) : Cut D := ⟨fun i => if i = index then 1 else 0, 0⟩

def sub {D : ℕ} (a b : Cut D) : Cut D := ⟨fun i => a.coefficient i - b.coefficient i, a.constant - b.constant⟩

def scale {D : ℕ} (q : ℚ) (a : Cut D) : Cut D := ⟨fun i => q * a.coefficient i, q * a.constant⟩

@[simp] theorem constant_eval {D : ℕ} (q : ℚ) (x : Fin D → ℚ) : (constant q).eval x = q := by simp [constant, Cut.eval, dot]

@[simp] theorem coordinate_eval {D : ℕ} (index : Fin D) (x : Fin D → ℚ) : (coordinate index).eval x = x index := by
  simp [coordinate, Cut.eval, dot]

@[simp] theorem sub_eval {D : ℕ} (a b : Cut D) (x : Fin D → ℚ) : (sub a b).eval x = a.eval x - b.eval x := by
  simp [sub, Cut.eval, dot, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem scale_eval {D : ℕ} (q : ℚ) (a : Cut D) (x : Fin D → ℚ) : (scale q a).eval x = q * a.eval x := by
  simp [scale, Cut.eval, dot, ← Finset.mul_sum, mul_assoc, mul_add]

/-- All members of a finite affine test family, as the list expected by
FiniteAffineGluing. -/
noncomputable def family {D : ℕ} {ι : Type} [Fintype ι] (f : ι → Cut D) : List (Cut D) := by
  classical
  exact (Finset.univ : Finset ι).toList.map f

def Satisfies {D : ℕ} (tests : List (Cut D)) (x : Fin D → ℚ) : Prop := ∀ cut ∈ tests, cut.eval x ≤ 0

@[simp] theorem satisfies_family {D : ℕ} {ι : Type} [Fintype ι] (f : ι → Cut D) (x : Fin D → ℚ) :
    Satisfies (family f) x ↔ ∀ i, (f i).eval x ≤ 0 := by
  classical
  simp [Satisfies, family]

@[simp] theorem satisfies_append {D : ℕ} (a b : List (Cut D)) (x : Fin D → ℚ) :
    Satisfies (a ++ b) x ↔ Satisfies a x ∧ Satisfies b x := by
  simp only [Satisfies, List.mem_append]
  constructor
  · intro h
    exact ⟨fun cut ha => h cut (.inl ha), fun cut hb => h cut (.inr hb)⟩
  · rintro ⟨ha, hb⟩ cut (hm | hm)
    · exact ha cut hm
    · exact hb cut hm

/-- Lower/upper affine forms are exactly the coordinate interval bounds. -/
def lowerForm {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ) (i : Fin N) : Cut (3 * N + 1) :=
  let x := coordinate (SegmentField.coordinateIndex (some (RationalTube.movingBlock phase, i)))
  if u i = v i then constant 0
  else if v i then sub (scale 2 x) (constant (1 / 2 + 2 * r))
  else sub (constant (3 / 2 - 2 * r)) (scale 2 x)

def upperForm {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ) (i : Fin N) : Cut (3 * N + 1) :=
  let x := coordinate (SegmentField.coordinateIndex (some (RationalTube.movingBlock phase, i)))
  if u i = v i then constant 1
  else if v i then sub (scale 2 x) (constant (1 / 2 - 2 * r))
  else sub (constant (3 / 2 + 2 * r)) (scale 2 x)

@[simp] theorem lowerForm_eval {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (i : Fin N) (x : Fin (3 * N + 1) → ℚ) :
    (lowerForm u v phase r i).eval x = RationalTube.coordinateLower (u i) (v i) (EndpointCaps.body x (RationalTube.movingBlock phase) i) r := by
  unfold lowerForm RationalTube.coordinateLower
  split_ifs <;> simp [EndpointCaps.body] <;> ring

@[simp] theorem upperForm_eval {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (i : Fin N) (x : Fin (3 * N + 1) → ℚ) :
    (upperForm u v phase r i).eval x = RationalTube.coordinateUpper (u i) (v i) (EndpointCaps.body x (RationalTube.movingBlock phase) i) r := by
  unfold upperForm RationalTube.coordinateUpper
  split_ifs <;> simp [EndpointCaps.body] <;> ring

/-- One upper/lower fixed-coordinate face, or the vacuous zero test if
this is the moving block. -/
def fixedForm {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (index : Fin 3 × Fin N × Bool) : Cut (3 * N + 1) :=
  let block := index.1
  let i := index.2.1
  let side := index.2.2
  let x := coordinate (SegmentField.coordinateIndex (some (block, i)))
  let c := RationalTube.point u v phase 0 block i
  if block = RationalTube.movingBlock phase then constant 0
  else if side then sub x (constant (c + r)) else sub (constant (c - r)) x

/-- The constant-moving-coordinate faces contribute the same two tests,
with vacuous tests when the endpoint bits differ. -/
def movingConstantForm {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (index : Fin N × Bool) : Cut (3 * N + 1) :=
  let i := index.1
  let x := coordinate (SegmentField.coordinateIndex (some (RationalTube.movingBlock phase, i)))
  let c := RationalTube.bit (u i)
  if u i = v i then
    if index.2 then sub x (constant (c + r)) else sub (constant (c - r)) x
  else constant 0

theorem fixed_forms_iff {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    (∀ index, (fixedForm u v phase r index).eval x ≤ 0) ↔ RationalTube.FixedFits (EndpointCaps.body x) u v phase r := by
  constructor
  · intro h block i hBlock
    have hLow := h (block, i, false)
    have hHigh := h (block, i, true)
    simp only [fixedForm, if_neg hBlock, Bool.false_eq_true, ↓reduceIte, sub_eval, constant_eval, coordinate_eval] at hLow
    simp only [fixedForm, if_neg hBlock, eq_self_iff_true, ↓reduceIte, sub_eval, constant_eval, coordinate_eval] at hHigh
    rw [abs_le]
    constructor <;> dsimp [EndpointCaps.body] <;> linarith
  · intro h index
    rcases index with ⟨block, i, side⟩
    by_cases hBlock : block = RationalTube.movingBlock phase
    · simp [fixedForm, hBlock]
    · have hClose := h block i hBlock
      rw [abs_le] at hClose
      dsimp only [EndpointCaps.body] at hClose
      cases side <;> simp [fixedForm, hBlock] <;> linarith

theorem moving_constant_forms_iff {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    (∀ index, (movingConstantForm u v phase r index).eval x ≤ 0) ↔
      ∀ i, RationalTube.constantCompatible (u i) (v i) (EndpointCaps.body x (RationalTube.movingBlock phase) i) r := by
  constructor
  · intro h i hBits
    have hLow := h (i, false)
    have hHigh := h (i, true)
    simp [movingConstantForm, hBits] at hLow hHigh
    rw [abs_le, hBits]
    constructor <;> dsimp [EndpointCaps.body] <;> linarith
  · intro h index
    rcases index with ⟨i, side⟩
    by_cases hBits : u i = v i
    · have hClose := h i hBits
      rw [abs_le, hBits] at hClose
      dsimp only [EndpointCaps.body] at hClose
      cases side <;> simp [movingConstantForm, hBits] <;> linarith
    · simp [movingConstantForm, hBits]

/-- Exact expansion of the finite max/min interval comparison. -/
theorem interval_iff {N : ℕ} (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    RationalTube.lower x u v phase r ≤ RationalTube.upper x u v phase r ↔
      (∀ i, RationalTube.coordinateLower (u i) (v i) (x (RationalTube.movingBlock phase) i) r ≤ 1) ∧
      (∀ j, 0 ≤ RationalTube.coordinateUpper (u j) (v j) (x (RationalTube.movingBlock phase) j) r) ∧
      ∀ i j, RationalTube.coordinateLower (u i) (v i) (x (RationalTube.movingBlock phase) i) r ≤
        RationalTube.coordinateUpper (u j) (v j) (x (RationalTube.movingBlock phase) j) r := by
  constructor
  · intro hInterval
    have hLo := (RationalTube.lower_le_iff x u v phase r (RationalTube.lower x u v phase r)).mp le_rfl
    have hHi := (RationalTube.le_upper_iff x u v phase r (RationalTube.lower x u v phase r)).mp hInterval
    exact ⟨fun i => (hLo.2 i).trans hHi.1, fun j => hLo.1.trans (hHi.2 j),
      fun i j => (hLo.2 i).trans (hHi.2 j)⟩
  · rintro ⟨hLower, hUpper, hPairs⟩
    apply (RationalTube.lower_le_iff x u v phase r (RationalTube.upper x u v phase r)).mpr
    refine ⟨(RationalTube.le_upper_iff x u v phase r 0).mpr ⟨by norm_num, hUpper⟩, ?_⟩
    intro i
    exact (RationalTube.le_upper_iff x u v phase r _).mpr ⟨hLower i, hPairs i⟩

/-- Complete explicit affine test list for the unchanged tube predicate. -/
noncomputable def tests {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ) : List (Cut (3 * N + 1)) :=
  family (fixedForm u v phase r) ++ family (movingConstantForm u v phase r) ++
    family (fun i => sub (lowerForm u v phase r i) (constant 1)) ++
    family (fun j => sub (constant 0) (upperForm u v phase r j)) ++
    family (fun index : Fin N × Fin N => sub (lowerForm u v phase r index.1) (upperForm u v phase r index.2))

/-- The actual rational tube predicate is exactly a finite affine
conjunction, including zero coordinates, identical endpoint bits, and ties. -/
theorem satisfies_tests_iff {N : ℕ} (u v : Fin N → Bool) (phase : Phase) (r : ℚ)
    (x : Fin (3 * N + 1) → ℚ) :
    Satisfies (tests u v phase r) x ↔ RationalTube.Fits (EndpointCaps.body x) u v phase r := by
  simp only [tests, satisfies_append, satisfies_family, sub_eval, constant_eval,
    lowerForm_eval, upperForm_eval, sub_nonpos]
  rw [fixed_forms_iff, moving_constant_forms_iff]
  constructor
  · rintro ⟨⟨⟨⟨hFixed, hMoving⟩, hLower⟩, hUpper⟩, hPair⟩
    exact ⟨hFixed, hMoving, (interval_iff (EndpointCaps.body x) u v phase r).mpr
      ⟨hLower, hUpper, fun i j => hPair (i, j)⟩⟩
  · rintro ⟨hFixed, hMoving, hInterval⟩
    obtain ⟨hLower, hUpper, hPair⟩ := (interval_iff (EndpointCaps.body x) u v phase r).mp hInterval
    exact ⟨⟨⟨⟨hFixed, hMoving⟩, hLower⟩, hUpper⟩,
      fun pair => hPair pair.1 pair.2⟩

end AffineTubeTests
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
